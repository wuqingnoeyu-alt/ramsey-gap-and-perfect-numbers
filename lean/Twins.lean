import Canonical
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
open Finset
namespace RamseyGap

/-- R(3,t) for positive t. -/
noncomputable def R (t : ℕ) := f (t-1)+1

theorem f_zero : f 0 = 0 := by
  obtain ⟨G,h,c⟩ := canonical.attain 0
  have k := finite_bound 0 h c
  rw [Fintype.card_fin,ceilingSize] at k
  omega

theorem f_one : f 1 = 2 := by
  have k := size_lower canonical 1 (by decide)
  have h := step_upper 0
  rw [f_zero] at h
  change f 1 ≤ 2 at h
  omega

theorem f_two : f 2 = 5 := by
  have k := size_lower canonical 2 (by decide)
  have h := step_upper 1
  rw [f_one] at h
  change f 2 ≤ 5 at h
  omega

theorem extremal_regular (j : ℕ) {G : SimpleGraph (Fin (f (j+1)))} [DecidableRel G.Adj]
    (tri : NoTri G) (bound : Bound G (j+1)) (eq : f (j+1)=f j+(j+1)+1) :
    ∀ x, G.degree x=j+1 := by
  classical
  intro x
  let N := G.neighborFinset x
  let B := insert x N
  let U := univ \ B
  have mem {v} (t : v ∈ N) : G.Adj x v := (G.mem_neighborFinset _ _).mp t
  have deg := bound N (fun _ hu _ hv => tri (mem hu) (mem hv))
  have xn : x ∉ N := fun g => G.irrefl (mem g)
  have size : B.card = N.card+1 := card_insert_of_notMem xn
  have total : U.card + B.card = f (j+1) := by
    have tmp := card_sdiff_add_card_eq_card (subset_univ B)
    rwa [card_univ,Fintype.card_fin] at tmp
  let e : U → Fin (f (j+1)) := Subtype.val
  have cap : Bound (restrictGraph G e) j := by
    intro T st
    have avoid {v} (hv : v ∈ T.image e) : v ∉ B := by
      obtain ⟨w,_,rfl⟩ := mem_image.mp hv
      exact (mem_sdiff.mp w.property).2
    have xn' : x ∉ T.image e := fun t => avoid t (mem_insert_self _ _)
    have ext : Stable G (insert x (T.image e)) := add_stable (push_stable e st)
      (fun y hy adj => avoid hy (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr adj)))
    have le := bound _ ext
    rw [card_insert_of_notMem xn',card_image_of_injective T (show Function.Injective e from
      Subtype.val_injective)] at le
    omega
  have le := canonical.up (restrict_tri tri e) cap
  rw [Fintype.card_coe] at le
  rw [← G.card_neighborFinset_eq_degree]
  change N.card=j+1
  omega

theorem f_three : f 3 = 8 := by
  classical
  have u := step_upper 2
  change f 3 ≤ f 2+4 at u
  have l := size_lower canonical 3 (by decide)
  have t := f_two
  by_contra ne
  have eq : f 3=9 := by omega
  obtain ⟨G,tri,cap⟩ := canonical.attain 3
  have reg := extremal_regular 2 tri cap (by change f 3=f 2+4; omega)
  have total := G.sum_degrees_eq_twice_card_edges
  simp only [reg, sum_const,card_univ,Fintype.card_fin, smul_eq_mul] at total
  omega

theorem gain_one {b : ℕ} (h : 3 ≤ b) : f b + 4 ≤ f (b+1) := by
  have e := universal_gain (a:=1) (by decide) (by omega) h
  rw [f_one,Nat.add_comm 1 b] at e
  omega

theorem gap_four {t : ℕ} (h : 4 ≤ t) : R t + 4 ≤ R (t+1) := by
  have e := gain_one (b:=t-1) (by omega)
  rw [show t-1+1=t by omega] at e
  simp only [R,Nat.add_sub_cancel]
  omega

theorem R_small : R 2 = 3 ∧ R 3 = 6 ∧ R 4 = 9 := by
  change f 1+1=3 ∧ f 2+1=6 ∧ f 3+1=9
  rw [f_one,f_two,f_three]
  decide

theorem twins_iff (t : ℕ) (h : 2 ≤ t) :
    R (t+1) = R t + 3 ↔ t = 2 ∨ t = 3 := by
  obtain ⟨c,d,e⟩ := R_small
  constructor
  · intro u
    by_contra bad
    have g := gap_four (t:=t) (by omega)
    omega
  · rintro (rfl|rfl)
    · change R 3=R 2+3
      omega
    · change R 4=R 3+3
      omega
end RamseyGap
