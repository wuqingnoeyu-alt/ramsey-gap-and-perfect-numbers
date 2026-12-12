import Perfect

namespace RamseyGap

/-- At order n, every triangle-free graph has an independent set of
    size at least t exactly when n reaches R t (for positive t). -/
theorem ramsey_threshold {t n : ℕ} (ht : 1 ≤ t) :
    R t ≤ n ↔ ∀ G : SimpleGraph (Fin n), NoTri G →
      ∃ S : Finset (Fin n), Stable G S ∧ t ≤ S.card := by
  have eq : R t ≤ n ↔ ¬achievable (t-1) n := by
    rw [attainable_iff, R]
    omega
  rw [eq]
  constructor
  · intro h G tri
    by_contra! fail
    exact h ⟨G,tri,fun S st => by have := fail S st; omega⟩
  · rintro h ⟨G,tri,bound⟩
    obtain ⟨S,st,big⟩ := h G tri
    have := bound S st
    omega

/-- The composition inequality in the usual two-parameter notation,
    with the first Ramsey argument 3 suppressed. -/
theorem composition {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) (ht : 4 ≤ t) :
    R s + R t + (s-1) ≤ R (s+t-1) := by
  have h := universal_gain (a:=s-1) (b:=t-1) (by omega) (by omega) (by omega)
  unfold R
  rw [show s+t-1-1 = s-1+(t-1) by omega]
  omega

/-- No assumption of consecutiveness is needed to recognize a twin pair. -/
theorem twin_values {s t : ℕ} (hs : 1 ≤ s) (lt : s < t) :
    R t = R s + 3 ↔ (s = 2 ∧ t = 3) ∨ (s = 3 ∧ t = 4) := by
  obtain ⟨c,d,e⟩ := R_small
  have one : R 1 = 1 := by simp [R,f_zero]
  have high (n : ℕ) (h : 5 ≤ n) : 12 ≤ R n := by
    have := size_lower canonical (n-1) (by omega)
    unfold R
    omega
  have mono (n : ℕ) (h : 2 ≤ n) : R n + 3 ≤ R (n+1) := by
    have k := three_gain canonical (n-1) (by
      have := size_lower canonical (n-1) (by omega)
      omega)
    rw [show n-1+1=n by omega] at k
    simp only [R,Nat.add_sub_cancel]
    omega
  constructor
  · intro heq
    by_cases a : s=1
    · rw [a, one] at heq
      by_cases b : 5 ≤ t
      · have := high t b
        omega
      rcases (show t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl <;> omega
    have bound : ∀ n : ℕ, s+1 ≤ n → R (s+1) ≤ R n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => have := mono j (by omega); omega
    have h := bound t lt
    have b := mono s (by omega)
    have near : t = s+1 := by
      by_contra ne
      have h1 := bound (t-1) (by omega)
      have h2 := mono (t-1) (by omega)
      rw [show t-1+1=t by omega] at h2
      omega
    have := (twins_iff s (by omega)).mp (by omega)
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

/-- The relation used for the inverse Ramsey function is single-valued
    and total on positive orders. -/
theorem height_unique (n : ℕ) (hn : 1 ≤ n) : ∃! p, Height n p := by
  classical
  have mono {i j : ℕ} (h : i ≤ j) (a : achievable i n) : achievable j n := by
    obtain ⟨G,t,b⟩ := a
    exact ⟨G,t,fun S st => le_trans (b S st) h⟩
  have ex : ∃ p, achievable p n := by
    refine ⟨n,(attainable_iff n n).mpr ?_⟩
    have := size_lower canonical n hn
    omega
  let k := Nat.find ex
  have ok : achievable k n := Nat.find_spec ex
  have pos : 1 ≤ k := by
    by_contra h
    have e : k = 0 := by omega
    rw [e,attainable_iff,f_zero] at ok
    omega
  refine ⟨k,⟨pos,Nat.find_min ex (show k-1 < k by omega),ok⟩,?_⟩
  rintro j ⟨_,bad,yes⟩
  have le : k ≤ j := Nat.find_min' ex yes
  by_contra ne
  exact bad (mono (by omega) ok)

end RamseyGap
