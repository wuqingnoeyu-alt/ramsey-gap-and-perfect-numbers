import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Image

namespace RamseyGap
open Finset

variable {V W I : Type} {H : SimpleGraph V} {K : SimpleGraph W} {a b : ℕ}

def NoTri (G : SimpleGraph V) :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → ¬ G.Adj y z

def Stable (G : SimpleGraph V) (T : Finset V) :=
  ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y

def Bound (G : SimpleGraph V) (n : ℕ) :=
  ∀ T, Stable G T → T.card ≤ n

def Port (H : SimpleGraph V) (K : SimpleGraph W) (p : I → W)
    (S : I → Bool → V → Prop) (b : ℕ) : Prop :=
  (∀ i c x y, S i c x → S i c y → ¬ H.Adj x y) ∧
  (∀ i j c d x, K.Adj (p i) (p j) → S i c x → ¬ S j d x) ∧
  ∀ (T : Finset V) (D : Finset I), Stable H T →
    (∀ i ∈ D, ∀ j ∈ D, ¬ K.Adj (p i) (p j)) →
    (∀ i ∈ D, ∀ c, ∀ x ∈ T, ¬ S i c x) → T.card + D.card ≤ b

def proj (p : I → W) : W ⊕ I → W
  | .inl x => x
  | .inr i => p i

def contact (p : I → W) (S : I → Bool → V → Prop) (v : V) : W ⊕ I → Prop
  | .inl x => ∃ i, p i = x ∧ S i false v
  | .inr i => S i true v

def relate (H : SimpleGraph V) (K : SimpleGraph W) (p : I → W)
    (S : I → Bool → V → Prop) : V ⊕ (W ⊕ I) → V ⊕ (W ⊕ I) → Prop
  | .inl x, .inl y => H.Adj x y
  | .inl x, .inr y => contact p S x y
  | .inr y, .inl x => contact p S x y
  | .inr y, .inr z => K.Adj (proj p y) (proj p z)

def graph (H : SimpleGraph V) (K : SimpleGraph W) (p : I → W)
    (S : I → Bool → V → Prop) : SimpleGraph (V ⊕ (W ⊕ I)) where
  Adj := relate H K p S
  symm := ⟨by rintro (x|x) (y|y) h <;> first | exact h | exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨by rintro (x|x) <;> first | exact H.irrefl | exact K.irrefl⟩

variable {p : I → W} {S : I → Bool → V → Prop}

theorem read_contact {y : W ⊕ I} {x : V} (h : contact p S x y) :
    ∃ i c, proj p y = p i ∧ S i c x := by
  cases y with
  | inl w =>
    obtain ⟨i,he,hi⟩ := h
    exact ⟨i,false,he.symm,hi⟩
  | inr i => exact ⟨i,true,rfl,h⟩

theorem no_triangle (hH : NoTri H) (hK : NoTri K) (hp : Function.Injective p)
    (valid : Port H K p S b) : NoTri (graph H K p S) := by
  have left (u v : V) (y : W ⊕ I) (a : contact p S u y) (d : contact p S v y) :
      ¬ H.Adj u v := by
    cases y with
    | inl w =>
      obtain ⟨i,ei,hi⟩ := a
      obtain ⟨j,ej,hj⟩ := d
      obtain rfl := hp (ei.trans ej.symm)
      exact valid.1 _ _ _ _ hi hj
    | inr i => exact valid.1 i true _ _ a d
  have right (u : V) (y z : W ⊕ I) (a : contact p S u y) (d : contact p S u z) :
      ¬ K.Adj (proj p y) (proj p z) := by
    obtain ⟨i,c,e,h⟩ := read_contact a
    obtain ⟨j,t,f,g⟩ := read_contact d
    rw [e,f]
    exact fun adj => valid.2.1 i j c t u adj h g
  rintro (x|x) (y|y) (z|z) xy xz yz
  · exact hH (x:=x) (y:=y) (z:=z) xy xz yz
  · exact left x y z xz yz xy
  · exact left x z y xy yz xz
  · exact right x y z xy xz yz
  · exact left y z x xy xz yz
  · exact right y x z xy yz xz
  · exact right z x y xz yz xy
  · exact hK (x:=proj p x) (y:=proj p y) (z:=proj p z) xy xz yz

theorem project_bound (cap : Bound K a) (hp : Function.Injective p)
    (valid : Port H K p S b) : Bound (graph H K p S) (a+b) := by
  classical
  intro W0 h
  let T := W0.toLeft
  let B := W0.toRight
  let D := B.toRight.filter (fun i => p i ∈ B.toLeft)
  have hT : Stable H T := by
    intro x hx y hy
    exact h (.inl x) (mem_toLeft.mp hx) (.inl y) (mem_toLeft.mp hy)
  have hB : ∀ x ∈ B, ∀ y ∈ B, ¬ K.Adj (proj p x) (proj p y) :=
    fun x hx y hy => h (.inr x) (mem_toRight.mp hx) (.inr y) (mem_toRight.mp hy)
  have small : (B.toLeft ∪ B.toRight.image p).card ≤ a := by
    have pull : ∀ w ∈ B.toLeft ∪ B.toRight.image p, ∃ z ∈ B, proj p z = w := by
      intro w hw
      rcases mem_union.mp hw with f|g
      · exact ⟨.inl w,mem_toLeft.mp f,rfl⟩
      · obtain ⟨i,hi,e⟩ := mem_image.mp g
        exact ⟨.inr i,mem_toRight.mp hi,e⟩
    apply cap
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := pull _ hx
    obtain ⟨v,hv,rfl⟩ := pull _ hy
    exact hB _ hu _ hv
  have bonus : T.card + D.card ≤ b := by
    apply valid.2.2 _ _ hT
    · intro i hi j hj
      exact hB (.inr i) (mem_toRight.mp (mem_filter.mp hi).1)
        (.inr j) (mem_toRight.mp (mem_filter.mp hj).1)
    · intro i hi c x hx
      have no (y) (hy : y ∈ B) : ¬ contact p S x y :=
        h (.inl x) (mem_toLeft.mp hx) (.inr y) (mem_toRight.mp hy)
      cases c with
      | false => exact fun e => no (.inl (p i)) (mem_toLeft.mp (mem_filter.mp hi).2) ⟨i,rfl,e⟩
      | true => exact no (.inr i) (mem_toRight.mp (mem_filter.mp hi).1)
  have capeq : B.toLeft ∩ B.toRight.image p = D.image p := by
    ext x
    constructor
    · intro e
      obtain ⟨l,r⟩ := mem_inter.mp e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp r
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,l⟩,rfl⟩
    · intro e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2,mem_image.mpr ⟨i,(mem_filter.mp hi).1,rfl⟩⟩
  have cu := card_union_add_card_inter B.toLeft (B.toRight.image p)
  rw [capeq, card_image_of_injective D hp, card_image_of_injective B.toRight hp] at cu
  have e1 : T.card + B.card = W0.card := card_toLeft_add_card_toRight
  have e2 : B.toLeft.card + B.toRight.card = B.card := card_toLeft_add_card_toRight
  omega

end RamseyGap
