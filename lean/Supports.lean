import Merge
namespace RamseyGap
open Finset
variable {V W I : Type} {H : SimpleGraph V} {K : SimpleGraph W} {a b : ℕ}

def Remote (H : SimpleGraph V) (x : Bool → V) (v : V) : Prop :=
  ∀ j, v ≠ x j ∧ ¬ H.Adj (x j) v

structure Fork (H : SimpleGraph V) (x w : Bool → V) : Prop where
  ends : ∀ j, H.Adj (x j) (x (!j))
  arm : ∀ i, ∃ j, H.Adj (x j) (w i) ∧ w i ≠ x (!j)
  separate : ∀ i v, Remote H x v → H.Adj (w i) v → ¬ H.Adj (w (!i)) v

def special (H : SimpleGraph V) (x w : Bool → V) (i : Bool) : Bool → V → Prop
  | false, v => H.Adj (x i) v ∧ v ≠ x (!i)
  | true, v => v = x i ∨ (Remote H x v ∧ H.Adj (w i) v)

def pad (H : SimpleGraph V) (x w : Bool → V) (z : V) : Bool → V → Prop
  | false, v => H.Adj z v
  | true, v => v = z ∨ ∃ i, H.Adj (w i) z ∧ v = x (!i)

def supports (H : SimpleGraph V) (x w : Bool → V) (z : I → V) : Bool ⊕ I → Bool → V → Prop
  | .inl i => special H x w i
  | .inr j => pad H x w (z j)

variable {x w : Bool → V} {z : I → V}

theorem opposite {i j : Bool} (e : i ≠ j) : j = !i := by
  cases i <;> cases j <;> simp_all

theorem special_ind (tri : NoTri H) (i c : Bool) (u v : V)
    (a : special H x w i c u) (b : special H x w i c v) : ¬ H.Adj u v := by
  cases c with
  | false => exact tri a.1 b.1
  | true =>
    rcases a with rfl|⟨m,g⟩ <;> rcases b with rfl|⟨n,h⟩
    · exact H.irrefl
    · exact (n i).2
    · exact fun adj => (m i).2 adj.symm
    · exact tri g h

theorem pad_ind {t : V} (tri : NoTri H) (f : Fork H x w) (r : Remote H x t)
    (c : Bool) (u v : V) (a : pad H x w t c u) (b : pad H x w t c v) :
    ¬ H.Adj u v := by
  cases c with
  | false => exact tri (x:=t) (y:=u) (z:=v) a b
  | true =>
    rcases a with rfl|⟨i,m,rfl⟩ <;> rcases b with rfl|⟨j,n,rfl⟩
    · exact H.irrefl
    · exact fun adj => (r (!j)).2 adj.symm
    · exact (r (!i)).2
    · by_cases e : i=j
      · subst j; exact H.irrefl
      rw [opposite e] at n
      exact (f.separate i t r m n).elim

theorem specials_disjoint (tri : NoTri H) (f : Fork H x w) (i c d : Bool) (v : V)
    (a : special H x w i c v) (b : special H x w (!i) d v) : False := by
  cases c <;> cases d
  · exact tri (f.ends i) a.1 b.1
  · rcases b with e|⟨r,_⟩
    · exact a.2 e
    · exact (r i).2 a.1
  · rcases a with e|⟨r,_⟩
    · exact b.2 (by simpa using e)
    · exact (r (!i)).2 b.1
  · rcases a with e|⟨r,g⟩ <;> rcases b with e'|⟨s,h⟩
    · exact (f.ends i).ne (e.symm.trans e')
    · exact (s i).1 e
    · exact (r (!i)).1 e'
    · exact f.separate i v r g h

theorem add_stable [DecidableEq V] {U : Finset V} {t : V}
    (h : Stable H U) (no : ∀ v ∈ U, ¬ H.Adj t v) : Stable H (insert t U) := by
  intro u hu v hv
  rcases mem_insert.mp hu with rfl|g <;> rcases mem_insert.mp hv with rfl|d
  · exact H.irrefl
  · exact no v d
  · exact fun e => no u g e.symm
  · exact h _ g _ d

theorem avoid_special (tri : NoTri H) (bound : Bound H b) (f : Fork H x w)
    (i : Bool) (U : Finset V) (st : Stable H U)
    (av : ∀ c, ∀ v ∈ U, ¬ special H x w i c v) : U.card + 1 ≤ b := by
  classical
  have missing : x i ∉ U := fun m => av true _ m (Or.inl rfl)
  by_cases e : x (!i) ∈ U
  · let T := U.erase (x (!i))
    have stableT : Stable H T :=
      fun _ hu _ hv => st _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2
    have rem (v) (hv : v ∈ T) : Remote H x v := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hv
      intro j
      by_cases eq : i=j
      · subst j
        exact ⟨fun h => missing (h ▸ mem), fun h => av false v mem ⟨h,ne⟩⟩
      · rw [opposite eq]
        exact ⟨ne, st _ e v mem⟩
    obtain ⟨j,arm,neq⟩ := f.arm i
    have wa : w i ∉ T := fun t => (rem _ t j).2 arm
    have wb : x (!j) ∉ insert (w i) T := by
      intro mem
      rcases mem_insert.mp mem with s|t
      · exact neq s.symm
      · exact (rem _ t (!j)).1 rfl
    have stw : Stable H (insert (w i) T) :=
      add_stable stableT (fun v hv h =>
        av true v (mem_erase.mp hv).2 (Or.inr ⟨rem v hv,h⟩))
    have full : Stable H (insert (x (!j)) (insert (w i) T)) := by
      apply add_stable stw
      intro v hv
      rcases mem_insert.mp hv with eq|t
      · rw [eq]
        exact tri (f.ends j) arm
      · exact (rem _ t (!j)).2
    have le := bound _ full
    rw [card_insert_of_notMem wb,card_insert_of_notMem wa] at le
    have eq : T.card = U.card-1 := card_erase_of_mem e
    omega
  · have enlarged : Stable H (insert (x i) U) := by
      apply add_stable st
      intro v hv h
      exact av false v hv ⟨h,fun eq => e (eq ▸ hv)⟩
    have le := bound _ enlarged
    rwa [card_insert_of_notMem missing] at le

theorem support_port (tri : NoTri H) (bound : Bound H b) (f : Fork H x w)
    (rz : ∀ j, Remote H x (z j)) (inj : Function.Injective z)
    (un : ∀ j l, ¬H.Adj (z j) (z l))
    {p : Bool ⊕ I → W}
    (host : ∀ u v, K.Adj (p u) (p v) ↔ ∃ i, u = .inl i ∧ v = .inl (!i)) :
    Port H K p (supports H x w z) b := by
  classical
  constructor
  · rintro (i|j) c s t l r
    · exact special_ind tri i c s t l r
    · exact pad_ind tri f (rz j) c s t l r
  constructor
  · intro u v c d t adj
    obtain ⟨i,rfl,rfl⟩ := (host u v).mp adj
    exact specials_disjoint tri f i c d t
  intro T D st ind miss
  let A := D.toRight.image z
  have pull (t) (ht : t ∈ A) : ∃ j ∈ D.toRight, z j = t := mem_image.mp ht
  have sep (s) (hs : s ∈ A) (t) (ht : t ∈ T) : ¬H.Adj s t := by
    obtain ⟨j,hj,rfl⟩ := pull _ hs
    exact miss _ (mem_toRight.mp hj) false _ ht
  have ds : Disjoint T A := by
    apply disjoint_left.mpr
    intro t ht ha
    obtain ⟨j,hj,rfl⟩ := pull _ ha
    exact miss _ (mem_toRight.mp hj) true _ ht (Or.inl rfl)
  have both : Stable H (T ∪ A) := by
    intro s hs t ht
    rcases mem_union.mp hs with l|l <;> rcases mem_union.mp ht with r|r
    · exact st _ l _ r
    · exact fun h => sep _ r _ l h.symm
    · exact sep _ l _ r
    · obtain ⟨j,_,rfl⟩ := pull _ l
      obtain ⟨m,_,rfl⟩ := pull _ r
      exact un j m
  have count : (T ∪ A).card = T.card + D.toRight.card := by
    rw [card_union_of_disjoint ds]
    exact congrArg (T.card + ·) (card_image_of_injective D.toRight inj)
  have small : D.toLeft.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact ind _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj)
      ((host _ _).mpr ⟨i,rfl,congrArg Sum.inl (opposite ne)⟩)
  have dd : D.toLeft.card + D.toRight.card = D.card := card_toLeft_add_card_toRight
  by_cases e : D.toLeft.Nonempty
  · obtain ⟨i,hi⟩ := e
    by_cases h : x (!i) ∈ T
    · have full : ∀ c, ∀ v ∈ T ∪ A, ¬ special H x w i c v := by
        intro c v hv
        rcases mem_union.mp hv with l|r
        · exact miss _ (mem_toLeft.mp hi) c v l
        obtain ⟨j,hj,rfl⟩ := pull _ r
        cases c with
        | false => exact fun g => (rz j i).2 g.1
        | true =>
          rintro (eq|⟨_,g⟩)
          · exact (rz j i).1 eq
          · exact miss _ (mem_toRight.mp hj) true _ h (Or.inr ⟨i,g,rfl⟩)
      have le := avoid_special tri bound f i _ both full
      omega
    · have m : x i ∉ T ∪ A := by
        intro e
        rcases mem_union.mp e with l|r
        · exact miss _ (mem_toLeft.mp hi) true _ l (Or.inl rfl)
        obtain ⟨j,_,g⟩ := pull _ r
        exact (rz j i).1 g
      have more : Stable H (insert (x i) (T ∪ A)) := by
        apply add_stable both
        intro v hv a1
        rcases mem_union.mp hv with l|r
        · exact miss _ (mem_toLeft.mp hi) false _ l ⟨a1,fun eq => h (eq ▸ l)⟩
        obtain ⟨j,_,rfl⟩ := pull _ r
        exact (rz j i).2 a1
      have le := bound _ more
      rw [card_insert_of_notMem m] at le
      omega
  · have zero : D.toLeft.card = 0 := by
      exact Nat.eq_zero_of_not_pos (fun pos => e (card_pos.mp pos))
    have le := bound _ both
    omega
end RamseyGap
