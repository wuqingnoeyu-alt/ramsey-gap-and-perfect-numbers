import Supports
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace RamseyGap

variable {V : Type} {H : SimpleGraph V} {a b : ℕ}

/-- Both extremal inequalities defining the usual triangle-free Ramsey function. -/
structure Ramsey (f : ℕ → ℕ) : Prop where
  up : ∀ {V : Type} [Fintype V] {j : ℕ} {H : SimpleGraph V}, NoTri H → Bound H j →
    Fintype.card V ≤ f j
  attain : ∀ j, ∃ H : SimpleGraph (Fin (f j)), NoTri H ∧ Bound H j

def two : SimpleGraph Bool where
  Adj := (· ≠ ·)
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem two_ok : NoTri two ∧ Bound two 1 := by
  constructor
  · rintro (_|_) (_|_) (_|_) h k l <;> first | exact h.ne rfl | exact k.ne rfl | exact l.ne rfl
  · exact fun T st => card_le_one.mpr fun x hx y hy => by
      by_contra ne
      exact st x hx y hy ne

variable {f : ℕ → ℕ}

theorem three_gain (r : Ramsey f) (m : ℕ) (positive : 1 ≤ f m) : f m + 3 ≤ f (m+1) := by
  classical
  obtain ⟨G,t,b⟩ := r.attain m
  let x : Fin (f m) := ⟨0,positive⟩
  let p : Unit → Bool := fun _ => false
  let S : Unit → Bool → Fin (f m) → Prop := fun _ c v =>
    if c then v=x else G.Adj x v
  have good : Port G two p S m := by
    constructor
    · rintro _ (_|_) u v l h
      · exact t (x:=x) (y:=u) (z:=v) l h
      · change u=x at l
        change v=x at h
        rw [l,h]
        exact G.irrefl
    constructor
    · exact fun _ _ _ _ _ e => (e.ne rfl).elim
    intro T D st _ miss
    have one : D.card ≤ 1 := card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim ..)
    by_cases e : D.Nonempty
    · obtain ⟨i,hi⟩ := e
      have n : x ∉ T := fun h => miss i hi true _ h rfl
      have st' : Stable G (insert x T) := add_stable st (miss i hi false)
      have le := b _ st'
      rw [card_insert_of_notMem n] at le
      omega
    · have z := Nat.eq_zero_of_not_pos (fun pos => e (card_pos.mp pos))
      have le := b _ st
      omega
  have inj : Function.Injective p := fun _ _ _ => Subsingleton.elim ..
  have le := r.up (no_triangle t two_ok.1 inj good) (project_bound two_ok.2 inj good)
  simp [Fintype.card_sum] at le
  rwa [Nat.add_comm m 1]

theorem size_lower (r : Ramsey f) (m : ℕ) (pos : 1 ≤ m) : 3*m ≤ f m + 1 := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      have le := r.up two_ok.1 two_ok.2
      rw [Fintype.card_bool] at le
      exact Nat.succ_le_succ le
    specialize ih (by omega)
    have step := three_gain r n (by omega)
    omega

def Sparse (H : SimpleGraph V) (b : ℕ) : Prop :=
  ∀ x y, H.Adj x y → ∃ T : Finset V, T.card = b-1 ∧ Stable H T ∧
    ∀ z ∈ T, z ≠ x ∧ z ≠ y ∧ ¬ H.Adj x z ∧ ¬ H.Adj y z

theorem thin [Fintype V] (tri : NoTri H) (bound : Bound H b) :
    ∃ G : SimpleGraph V, NoTri G ∧ Bound G b ∧ Sparse G b := by
  classical
  let edges (K : SimpleGraph V) := (univ : Finset (V × V)).filter (fun ab => K.Adj ab.1 ab.2)
  have getE (A : SimpleGraph V) (e : V × V) (he : e ∈ edges A) : A.Adj e.1 e.2 := (mem_filter.mp he).2
  let prop (n : ℕ) := ∃ G : SimpleGraph V, NoTri G ∧ Bound G b ∧ (edges G).card = n
  have ex : ∃ n, prop n := ⟨_, H,tri,bound,rfl⟩
  obtain ⟨G,t,d,size⟩ := Nat.find_spec ex
  refine ⟨G,t,d,?_⟩
  intro x y xy
  let K : SimpleGraph V :=
    { Adj := fun a c => G.Adj a c ∧ (a ≠ x ∨ c ≠ y) ∧ (c ≠ x ∨ a ≠ y)
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have sub : edges K ⊂ edges G := by
    refine ⟨fun e he => mem_filter.mpr ⟨mem_univ _,(getE K e he).1⟩,?_⟩
    intro s
    have m : (x,y) ∈ edges K := s (mem_filter.mpr ⟨mem_univ _,xy⟩)
    rcases (getE K _ m).2.1 with u|v
    · exact u rfl
    · exact v rfl
  have notcap : ¬ Bound K b := by
    intro hyp
    have kt : NoTri K := fun _ _ _ g h e => t g.1 h.1 e.1
    have le := Nat.find_min' ex (m:=(edges K).card) ⟨K,kt,hyp,rfl⟩
    rw [← size] at le
    exact (not_le.mpr (card_lt_card sub)) le
  unfold Bound at notcap
  push Not at notcap
  obtain ⟨U,st,large⟩ := notcap
  have need (e : x ∈ U → y ∈ U → False) : False := by
    have old : Stable G U := by
      intro i hi j hj g
      apply st i hi j hj
      refine ⟨g,?_,?_⟩
      · by_cases l : i=x
        · exact .inr (fun eq => e (l ▸ hi) (eq ▸ hj))
        · exact .inl l
      · by_cases l : j=x
        · exact .inr (fun eq => e (l ▸ hj) (eq ▸ hi))
        · exact .inl l
    exact (not_le.mpr large) (d U old)
  have hx : x ∈ U := by by_contra z; exact need (fun h _ => z h)
  have hy : y ∈ U := by by_contra z; exact need (fun _ h => z h)
  let D := (U.erase x).erase y
  have cy : y ∈ U.erase x := mem_erase.mpr ⟨xy.ne.symm,hy⟩
  have cd : D.card = U.card - 1 - 1 := by
    rw [show D=(U.erase x).erase y from rfl,card_erase_of_mem cy,card_erase_of_mem hx]
  obtain ⟨T,ss,cT⟩ := exists_subset_card_eq (show b-1 ≤ D.card by omega)
  have get (u) (hu : u ∈ T) : u ≠ x ∧ u ≠ y ∧ u ∈ U := by
    obtain ⟨ny,mem⟩ := mem_erase.mp (ss hu)
    exact ⟨(mem_erase.mp mem).1,ny,(mem_erase.mp mem).2⟩
  refine ⟨T,cT,?_,?_⟩
  · intro u hu v hv l
    exact st _ (get u hu).2.2 _ (get v hv).2.2
      ⟨l,.inl (get u hu).1,.inl (get v hv).1⟩
  · intro z hz
    obtain ⟨l,h,j⟩ := get z hz
    exact ⟨l,h,fun g => st x hx z j ⟨g,.inr h,.inl l⟩,
               fun g => st y hy z j ⟨g,.inr h,.inl l⟩⟩
end RamseyGap
