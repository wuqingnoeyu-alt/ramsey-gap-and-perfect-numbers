import Extreme
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

namespace RamseyGap
open Finset
variable {V : Type} {H : SimpleGraph V} {b : ℕ}

theorem private_one [DecidableEq V] (tri : NoTri H) {A : Finset V}
    (st : Stable H A) (cap : Bound H A.card) {v : V} (hv : v ∈ A)
    {x y : V} (xx : x ∉ A) (yy : y ∉ A) (xv : H.Adj x v) (yv : H.Adj y v)
    (ux : ∀ z ∈ A, H.Adj x z → z = v) (uy : ∀ z ∈ A, H.Adj y z → z = v) :
    x = y := by
  by_contra ne
  have nx : x ∉ A.erase v := fun h => xx (mem_erase.mp h).2
  have ny : y ∉ insert x (A.erase v) := fun h =>
    (mem_insert.mp h).elim (Ne.symm ne) (fun mem => yy (mem_erase.mp mem).2)
  have t : Stable H (A.erase v) := fun _ h _ l => st _ (mem_erase.mp h).2 _ (mem_erase.mp l).2
  have tx : Stable H (insert x (A.erase v)) :=
    add_stable t (fun z hz adj => (mem_erase.mp hz).1 (ux z (mem_erase.mp hz).2 adj))
  have ty : Stable H (insert y (insert x (A.erase v))) := by
    apply add_stable tx
    intro z hz
    rcases mem_insert.mp hz with e|m
    · rw [e]; exact tri yv.symm xv.symm
    · exact fun h => (mem_erase.mp m).1 (uy z (mem_erase.mp m).2 h)
  have q := cap _ ty
  rw [card_insert_of_notMem ny,card_insert_of_notMem nx,card_erase_of_mem hv] at q
  omega

theorem centre [Fintype V] (tri : NoTri H) (bound : Bound H b)
    (large : 5*b < 2*Fintype.card V) :
    ∃ x y u v, H.Adj x y ∧ H.Adj x u ∧ H.Adj x v ∧ y≠u ∧ y≠v ∧ u≠v := by
  classical
  let fam := (univ : Finset (Finset V)).filter (Stable H)
  have ne : fam.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,
    fun _ m => (notMem_empty _ m).elim⟩⟩
  obtain ⟨A,hA,mx⟩ := fam.exists_max_image card ne
  have st : Stable H A := (mem_filter.mp hA).2
  have cap : Bound H A.card :=
    fun T h => mx T (mem_filter.mpr ⟨mem_univ _,h⟩)
  let B := univ \ A
  let N (v) := A.filter (fun u => H.Adj v u)
  let P := B.filter (fun v => (N v).card = 1)
  have one (v) (hv : v ∈ B) : 0 < (N v).card := by
    by_contra! fail
    have ns : ∀ u ∈ A, ¬ H.Adj v u := by
      intro u hu h
      exact (not_lt.mpr fail) (card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩⟩)
    have j := cap _ (add_stable st ns)
    rw [card_insert_of_notMem (mem_sdiff.mp hv).2] at j
    omega
  have privateBound : P.card ≤ A.card := by
    have find (v : V) (hv : v ∈ P) : ∃ u, N v = {u} :=
      card_eq_one.mp (mem_filter.mp hv).2
    choose g h using find
    let f : P → V := fun t => g t.val t.property
    have spec (t : P) : t.val ∉ A ∧ f t ∈ A ∧ H.Adj t.val (f t) ∧
        ∀ z ∈ A, H.Adj t.val z → z = f t := by
      have eq : N t.val = {f t} := h t.val t.property
      have m : f t ∈ N t.val := by rw [eq]; exact mem_singleton_self _
      refine ⟨(mem_sdiff.mp (mem_filter.mp t.property).1).2,
        (mem_filter.mp m).1,(mem_filter.mp m).2,?_⟩
      intro z hz adj
      have zz : z ∈ N t.val := mem_filter.mpr ⟨hz,adj⟩
      rw [eq] at zz
      exact mem_singleton.mp zz
    have inj : Function.Injective f := by
      intro s t e
      obtain ⟨ms,ha,hs,us⟩ := spec s
      obtain ⟨mt,_,ht,ut⟩ := spec t
      rw [←e] at ht ut
      exact Subtype.ext (private_one tri st cap ha ms mt hs ht us ut)
    have le : (P.attach.image f).card ≤ A.card :=
      card_le_card (by
        intro u hu
        obtain ⟨t,_,rfl⟩ := mem_image.mp hu
        exact (spec t).2.1)
    rwa [card_image_of_injective _ inj,card_attach] at le
  by_contra no
  have col (u : V) : (B.filter (fun v => H.Adj v u)).card ≤ 2 := by
    by_contra! many
    obtain ⟨y,hy,s,hs,t,ht,d,e,f⟩ := two_lt_card.mp many
    exact no ⟨u,y,s,t,(mem_filter.mp hy).2.symm,(mem_filter.mp hs).2.symm,
      (mem_filter.mp ht).2.symm,d,e,f⟩
  have total : ∑ v ∈ B, (N v).card ≤ A.card*2 := by
    calc
      _ = ∑ v ∈ B, ∑ u ∈ A, if H.Adj v u then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro v _
        simp [N,sum_boole]
      _ = ∑ u ∈ A, ∑ v ∈ B, if H.Adj v u then 1 else (0 : ℕ) := sum_comm
      _ ≤ ∑ _ ∈ A, (2:ℕ) := by
        apply sum_le_sum
        intro u _
        simpa only [sum_boole,Nat.cast_id] using col u
      _ = _ := by simp
  have lower : B.card*2 ≤ (∑ v ∈ B, (N v).card) + P.card := by
    calc
      _ = ∑ _ ∈ B, (2:ℕ) := by simp
      _ ≤ ∑ v ∈ B, ((N v).card + if (N v).card = 1 then 1 else 0) := by
        apply sum_le_sum
        intro v hv
        have e := one v hv
        split <;> omega
      _ = _ := by simp [sum_add_distrib,sum_boole,P]
  have totalcard : B.card + A.card = Fintype.card V := by
    simpa only [B,card_univ] using card_sdiff_add_card_eq_card (subset_univ A)
  have top := bound _ st
  omega

def duo (x y : V) : Bool → V | false => x | true => y

theorem find_fork [Fintype V] (tri : NoTri H) (bound : Bound H b)
    (large : 5*b < 2*Fintype.card V) : ∃ x w : Bool → V, Fork H x w := by
  obtain ⟨c,y,u,v,cy,cu,cv,yu,yv,uv⟩ := centre tri bound large
  let r := duo c y
  by_cases e : ∃ s, Remote H r s ∧ H.Adj u s ∧ H.Adj v s
  · obtain ⟨s,rs,us,vs⟩ := e
    let z := duo c u
    refine ⟨z,duo v s,?_,?_,?_⟩
    · rintro (_|_)
      · exact cu
      · exact cu.symm
    · rintro (_|_)
      · exact ⟨false,cv,uv.symm⟩
      · exact ⟨true,us,(rs false).1⟩
    · rintro (_|_) t _ h j
      · exact tri vs h j
      · exact tri vs.symm h j
  · refine ⟨r,duo u v,?_,?_,?_⟩
    · rintro (_|_)
      · exact cy
      · exact cy.symm
    · rintro (_|_)
      · exact ⟨false,cu,yu.symm⟩
      · exact ⟨false,cv,yv.symm⟩
    · rintro (_|_) s h j k
      · exact e ⟨s,h,j,k⟩
      · exact e ⟨s,h,k,j⟩

end RamseyGap
