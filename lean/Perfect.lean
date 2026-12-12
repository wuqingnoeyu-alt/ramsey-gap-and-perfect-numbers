import Twins
open Finset
namespace RamseyGap

/-- Realizability at each order, not just the largest one. -/
theorem attainable_iff (b n : ℕ) : achievable b n ↔ n ≤ f b := by
  classical
  constructor
  · rintro ⟨G,t,c⟩
    simpa using canonical.up t c
  · intro l
    obtain ⟨G,t,c⟩ := canonical.attain b
    let i := Fin.castLE l
    refine ⟨restrictGraph G i,restrict_tri t i,?_⟩
    intro S h
    have x := c _ (push_stable i h)
    rwa [card_image_of_injective S (show Function.Injective i from
      fun _ _ eq => Fin.ext (congrArg (fun v : Fin (f b) => v.val) eq))] at x

/-- Positive-order inverse Ramsey function of Gyárfás, Sebő and Trotignon. -/
def Height (n p : ℕ) := 1 ≤ p ∧ ¬achievable (p-1) n ∧ achievable p n

theorem height_iff {n p : ℕ} :
    Height n p ↔ 1 ≤ p ∧ f (p-1) < n ∧ n ≤ f p := by
  simp only [Height,attainable_iff,not_le]

def Perfect (n : ℕ) : Prop :=
  (∀ t : ℕ, 2 ≤ t → n ≠ R t) ∧
  ∃ u v p q : ℕ, n = u+v ∧ 5 ≤ u ∧ 5 ≤ v ∧ Odd u ∧ Odd v ∧
    Height u p ∧ Height v q ∧ Height n (p+q)

theorem sum_ceiling {p q : ℕ} (hp : 2 ≤ p) (le : p ≤ q) (hq : 3 ≤ q) :
    f p + f q ≤ R (p+q) := by
  have j := universal_gain (a:=p-1) (b:=q) (by omega) (by omega) hq
  have z := step_upper (p-1)
  rw [show p-1+1=p by omega] at z
  rw [show p-1+q=p+q-1 by omega] at j
  unfold R
  omega

theorem sum_forces_ten {n u v p q : ℕ}
    (notR : ∀ t : ℕ, 2 ≤ t → n ≠ R t)
    (sum : n = u+v) (hu : 5 ≤ u) (hv : 5 ≤ v)
    (s : Height u p) (t : Height v q) (w : Height n (p+q)) : n=10 := by
  obtain ⟨l,_,ub⟩ := height_iff.mp s
  obtain ⟨r,_,vb⟩ := height_iff.mp t
  obtain ⟨_,lo,_⟩ := height_iff.mp w
  have pl : 2 ≤ p := by
    by_contra h
    rw [show p=1 by omega,f_one] at ub
    omega
  have ql : 2 ≤ q := by
    by_contra h
    rw [show q=1 by omega,f_one] at vb
    omega
  have ne := notR (p+q) (by omega)
  have strict : R (p+q) < n := by unfold R at *; omega
  by_cases p2 : p=2 ∧ q=2
  · rw [p2.1,f_two] at ub
    rw [p2.2,f_two] at vb
    omega
  rcases le_total p q with h|h
  · have x := sum_ceiling pl h (by omega)
    omega
  · have x := sum_ceiling ql h (by omega)
    rw [Nat.add_comm q p] at x
    omega

theorem perfect_iff (n : ℕ) : Perfect n ↔ n=10 := by
  constructor
  · rintro ⟨h,u,v,p,q,e,i,j,_,_,s,t,w⟩
    exact sum_forces_ten h e i j s t w
  rintro rfl
  have five : Height 5 2 := by
    rw [height_iff]
    change 1 ≤ 2 ∧ f 1 < 5 ∧ 5 ≤ f 2
    rw [f_one,f_two]
    decide
  have ten : Height 10 4 := by
    rw [height_iff]
    change 1 ≤ 4 ∧ f 3 < 10 ∧ 10 ≤ f 4
    have h := size_lower canonical 4 (by decide)
    rw [f_three]
    omega
  refine ⟨?_,5,5,2,2,rfl,by decide,by decide,⟨2,rfl⟩,⟨2,rfl⟩,five,five,ten⟩
  intro t ht
  obtain ⟨c,d,e⟩ := R_small
  by_cases l : 5 ≤ t
  · have high := size_lower canonical (t-1) (by omega)
    unfold R
    omega
  rcases (show t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl <;> omega

/-- Gyárfás, Sebő and Trotignon (2012), Conjecture 3.23. -/
theorem gst_323 (n : ℕ) :
    Perfect n ↔ Even n ∧ ∃ t : ℕ, 2 ≤ t ∧ n-1=R (t+1) ∧ R (t+1)=R t+3 := by
  rw [perfect_iff]
  obtain ⟨_,d,e⟩ := R_small
  constructor
  · rintro rfl
    refine ⟨⟨5,rfl⟩,3,by decide,?_,?_⟩
    · exact e.symm
    · change R 4=R 3+3
      omega
  rintro ⟨⟨m,hm⟩,t,l,s,k⟩
  rcases (twins_iff t l).mp k with rfl|rfl
  · change n-1=R 3 at s
    omega
  · change n-1=R 4 at s
    omega

end RamseyGap
