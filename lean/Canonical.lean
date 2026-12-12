import Gain
open Finset
namespace RamseyGap

variable {V W : Type} {H : SimpleGraph V} {a b : ℕ}
def restrictGraph (G : SimpleGraph V) (h : W → V) : SimpleGraph W where
  Adj x y := G.Adj (h x) (h y)
  symm := ⟨fun _ _ g => g.symm⟩
  loopless := ⟨fun _ => G.irrefl⟩

theorem restrict_tri (t : NoTri H) (h : W → V) :
    NoTri (restrictGraph H h) := fun _ _ _ a b => t a b

theorem push_stable [DecidableEq V] (h : W → V) {T : Finset W}
    (st : Stable (restrictGraph H h) T) : Stable H (T.image h) := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact st _ hu _ hv

theorem remove_closed [Fintype V] (h : NoTri H) (cap : Bound H (b+1)) (x : V) :
    ∃ (R : Finset V) (J : SimpleGraph R),
      NoTri J ∧ Bound J b ∧ Fintype.card V ≤ R.card + (b+1)+1 := by
  classical
  let N := univ.filter (H.Adj x)
  let B := insert x N
  let R := univ \ B
  have deg : N.card ≤ b+1 := cap N (fun _ hu _ hv => h (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have xn : x ∉ N := fun g => H.irrefl (mem_filter.mp g).2
  have size : B.card = N.card+1 := card_insert_of_notMem xn
  have eq : R.card + B.card = Fintype.card V := by
    rw [←card_univ]; exact card_sdiff_add_card_eq_card (subset_univ B)
  let e : R → V := Subtype.val
  refine ⟨R,restrictGraph H e,restrict_tri h e,?_,by omega⟩
  intro T st
  have ab {v} (hv : v ∈ T.image e) : v ∉ B := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp w.property).2
  have xn' : x ∉ T.image e := fun g => ab g (mem_insert_self _ _)
  have st' : Stable H (insert x (T.image e)) :=
    add_stable (push_stable e st) (fun y hy adj =>
      ab hy (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,adj⟩)))
  have le := cap _ st'
  rw [card_insert_of_notMem xn',card_image_of_injective T (show Function.Injective e from
    Subtype.val_injective)] at le
  omega

def ceilingSize : ℕ → ℕ
  | 0 => 0
  | n+1 => ceilingSize n + (n+1) + 1

theorem finite_bound (j : ℕ) : ∀ {V : Type} [Fintype V] {G : SimpleGraph V},
    NoTri G → Bound G j → Fintype.card V ≤ ceilingSize j := by
  induction j with
  | zero =>
    intro V _ G _ cap
    cases isEmpty_or_nonempty V with
    | inl e => simp [ceilingSize]
    | inr e =>
      obtain ⟨x⟩ := e
      have le := cap {x} (by
        intro i hi j hj
        rw [mem_singleton.mp hi,mem_singleton.mp hj]
        exact G.irrefl)
      simp at le
  | succ n ih =>
    intro V _ G tri cap
    cases isEmpty_or_nonempty V with
    | inl e => simp
    | inr e =>
      obtain ⟨x⟩ := e
      obtain ⟨R,J,t,b,c⟩ := remove_closed tri cap x
      have lo := ih t b
      rw [Fintype.card_coe] at lo
      rw [ceilingSize]
      omega

def achievable (b n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), NoTri G ∧ Bound G b

noncomputable def f (b : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (achievable b) (ceilingSize b)

theorem canonical : Ramsey f := by
  classical
  constructor
  · intro V _ j G tri cap
    let h := (Fintype.equivFin V).symm
    have real : achievable j (Fintype.card V) := by
      refine ⟨restrictGraph G h,restrict_tri tri h,?_⟩
      intro T st
      have le := cap _ (push_stable h st)
      rwa [card_image_of_injective T h.injective] at le
    exact Nat.le_findGreatest (finite_bound j tri cap) real
  · intro j
    let empty : SimpleGraph (Fin 0) :=
      {Adj := fun _ _ => False, symm := ⟨fun _ _ h => h⟩, loopless := ⟨fun _ h => h⟩}
    have zero : achievable j 0 := by
      refine ⟨empty,fun _ _ _ h => h.elim,?_⟩
      intro T _
      have le := card_le_univ T
      rw [Fintype.card_fin] at le
      omega
    exact Nat.findGreatest_spec (Nat.zero_le (ceilingSize j)) zero

theorem step_upper (n : ℕ) : f (n+1) ≤ f n+(n+1)+1 := by
  obtain ⟨H,h,b⟩ := canonical.attain (n+1)
  have lo := size_lower canonical (n+1) (by omega)
  obtain ⟨R,J,t,cap,c⟩ := remove_closed h b ⟨0,by omega⟩
  have le := canonical.up t cap
  rw [Fintype.card_fin] at c
  rw [Fintype.card_coe] at le
  omega

/-- The constructive gain for f defined by finite maximum. -/
theorem universal_gain (ha : 1 ≤ a) (ab : a ≤ b) (hb : 3 ≤ b) :
    f a + f b + a + 1 ≤ f (a+b) := merge_gain canonical ha ab hb

end RamseyGap
