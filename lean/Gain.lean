import Branches
open Finset
namespace RamseyGap
variable {V : Type} {H : SimpleGraph V} {a b : ℕ} {f : ℕ → ℕ}

theorem get_rows (s : Sparse H b) (x : Bool → V) (xy : H.Adj (x false) (x true))
    (le : a ≤ b) :
    ∃ z : Fin (a-1) → V, Function.Injective z ∧
      (∀ j, Remote H x (z j)) ∧ ∀ j l, ¬H.Adj (z j) (z l) := by
  classical
  obtain ⟨T,card,st,n⟩ := s _ _ xy
  obtain ⟨U,r,c⟩ := exists_subset_card_eq (show a-1 ≤ T.card by omega)
  let e := (Fintype.equivFinOfCardEq (α := ↥U) ((Fintype.card_coe U).trans c)).symm
  let z (j) := (e j).val
  have mem (j) : z j ∈ T := r (e j).property
  refine ⟨z,fun _ _ eq => e.injective (Subtype.ext eq),?_,fun j l => st _ (mem j) _ (mem l)⟩
  intro j i
  obtain ⟨l,r',nl,nr⟩ := n _ (mem j)
  cases i
  · exact ⟨l,nl⟩
  · exact ⟨r',nr⟩

theorem base_ports (s : Sparse H a) {x y : V} (xy : H.Adj x y) :
    ∃ p : Bool ⊕ Fin (a-1) → V, Function.Injective p ∧
    ∀ u v, H.Adj (p u) (p v) ↔ ∃ i, u = .inl i ∧ v = .inl (!i) := by
  let d := duo x y
  obtain ⟨z,inj,remote,ind⟩ := get_rows s d xy (le_refl a)
  let p : Bool ⊕ Fin (a-1) → V := Sum.elim d z
  have pair (i : Bool) : H.Adj (d i) (d (!i)) := by
    cases i
    · exact xy
    · exact xy.symm
  refine ⟨p,?_,?_⟩
  · rintro (i|j) (l|m) eq
    · by_cases e : i=l
      · rw [e]
      · rw [opposite e] at eq
        exact ((pair i).ne eq).elim
    · exact ((remote m i).1 eq.symm).elim
    · exact ((remote j l).1 eq).elim
    · exact congrArg Sum.inr (inj eq)
  intro u v
  constructor
  · intro g
    rcases u with i|j <;> rcases v with l|m
    · have ne : i≠l := by rintro rfl;exact g.ne rfl
      exact ⟨i,rfl,congrArg Sum.inl (opposite ne)⟩
    · exact ((remote m i).2 g).elim
    · exact ((remote j l).2 g.symm).elim
    · exact (ind j m g).elim
  · rintro ⟨i,rfl,rfl⟩
    exact pair i

/-- Conditional only on the two extremal properties that define f.
    No Ramsey step sizes or numerical Ramsey hypotheses are assumed. -/
theorem merge_gain (r : Ramsey f) (ha : 1 ≤ a) (ab : a ≤ b) (hb : 3 ≤ b) :
    f a + f b + a + 1 ≤ f (a+b) := by
  classical
  obtain ⟨G,tg,sg⟩ := r.attain a
  obtain ⟨K,tk,ck,mk⟩ := thin tg sg
  obtain ⟨H0,th0,ch0⟩ := r.attain b
  obtain ⟨H,th,ch,mh⟩ := thin th0 ch0
  have la := size_lower r a ha
  have lb := size_lower r b (by omega)
  have edge : ∃ u v, K.Adj u v := by
    by_contra! no
    have all : Stable K univ := fun u _ v _ => no u v
    have le := ck _ all
    rw [card_univ,Fintype.card_fin] at le
    omega
  obtain ⟨u,v,uv⟩ := edge
  obtain ⟨p,hp,host⟩ := base_ports mk uv
  obtain ⟨x,w,fork⟩ := find_fork th ch (by rw [Fintype.card_fin]; omega)
  obtain ⟨z,inj,rem,ind⟩ := get_rows mh x (fork.ends false) ab
  have valid := support_port th ch fork rem inj ind host
  have tr := no_triangle th tk hp valid
  have cap := project_bound ck hp valid
  have le := r.up tr cap
  simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] at le
  omega

end RamseyGap
