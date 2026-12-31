import Ordinary.Basic
import Ordinary.Fiber
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-! Counting ordinary ordered pairs. We keep complete residue classes and add a
small set in the zero class. For each vertex of a complete class, count the
partners from the prescribed classes, then count both orientations of the
tangent separately. -/

namespace Ordinary

open Finset

variable {p m : ℕ} [NeZero p] [NeZero m]

def block (m : ℕ) [NeZero m] (A : Finset (ZMod p)) : Finset (ZMod (p*m)) :=
  A.biUnion (fiber m)

@[simp] theorem mem_block {x : ZMod (p*m)} {A : Finset (ZMod p)} :
    x ∈ block m A ↔ proj p m x ∈ A := by
  simp [block]

@[simp] theorem card_block (m : ℕ) [NeZero m] (A : Finset (ZMod p)) :
    (block m A).card = A.card * m := by
  have hd : (A : Set (ZMod p)).PairwiseDisjoint (fiber m) := by
    intro a _ b _ hn
    exact disjoint_left.mpr fun _ h₁ h₂ => hn ((mem_fiber.mp h₁).symm.trans (mem_fiber.mp h₂))
  rw [block, card_biUnion hd]
  simp

def config (A : Finset (ZMod p)) (T : Finset (ZMod m)) : Finset (ZMod (p*m)) :=
  block m A ∪ T.image (incl p m)

theorem card_config {A : Finset (ZMod p)} (hA : 0 ∉ A) (T : Finset (ZMod m)) :
    (config A T).card = A.card * m + T.card := by
  have hd : Disjoint (block m A) (T.image (incl p m)) := by
    refine disjoint_left.mpr ?_
    intro x hx ht
    obtain ⟨y,_,rfl⟩ := mem_image.mp ht
    exact hA (by simpa using hx)
  rw [config, card_union_of_disjoint hd, card_block, card_image_of_injective _ (incl_inj p m)]

theorem in_config {A : Finset (ZMod p)} {T : Finset (ZMod m)} {x : ZMod (p*m)}
    (h : proj p m x ∈ A) : x ∈ config A T :=
  mem_union_left _ (mem_block.mpr h)

def dbl {n : ℕ} (x : ZMod n) := -(x+x)

@[simp] theorem proj_dbl (x : ZMod (p*m)) : proj p m (dbl x) = dbl (proj p m x) := by
  simp [dbl]

private theorem count_rows {n : ℕ} [NeZero n] (X B : Finset (ZMod n))
    (N : ZMod n → Finset (ZMod n)) (d : ℕ) (hb : B ⊆ X)
    (hd : ∀ x ∈ B, d ≤ (N x).card)
    (hn : ∀ x ∈ B, ∀ y ∈ N x, y ∈ X ∧ x ≠ y ∧ -(x+y) ∉ X)
    (ht : ∀ x ∈ B, dbl x ∈ X ∧ x ≠ dbl x ∧ x ≠ dbl (dbl x)) :
    B.card * (d + 2) ≤ arcs X := by
  classical
  let row (x : ZMod n) := (N x).image (fun y => (x,y))
  let U := B.biUnion row
  let L := B.image (fun x => (x,dbl x))
  let R := B.image (fun x => (dbl x,x))
  have hd₀ : (B : Set (ZMod n)).PairwiseDisjoint row := by
    intro x _ y _ hxy
    refine disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    obtain ⟨b,_,hb'⟩ := mem_image.mp he'
    exact hxy (congrArg Prod.fst hb').symm
  have hu : B.card * d ≤ U.card := by
    rw [show U = B.biUnion row from rfl, card_biUnion hd₀]
    calc
      _ = ∑ _ ∈ B, d := by simp
      _ ≤ _ := sum_le_sum fun x hx => by
        simp only [row, card_image_of_injective _ (show Function.Injective
          (fun y : ZMod n => (x,y)) from fun _ _ h => congrArg Prod.snd h)]
        exact hd x hx
  have hl : L.card = B.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hr : R.card = B.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have dlr : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro e el er
    obtain ⟨x,hx,rfl⟩ := mem_image.mp el
    obtain ⟨y,_,he⟩ := mem_image.mp er
    obtain ⟨hy,rfl⟩ := Prod.mk.inj he
    exact (ht x hx).2.2 hy.symm
  have et (x : ZMod n) : -(x + dbl x) = x := by unfold dbl; abel
  have dr : Disjoint U (L ∪ R) := by
    refine disjoint_left.mpr ?_
    intro e eu ev
    obtain ⟨x,hx,hex⟩ := mem_biUnion.mp eu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hex
    apply (hn x hx y hy).2.2
    rcases mem_union.mp ev with el | er
    · obtain ⟨a,ha,he⟩ := mem_image.mp el
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [et]
      exact hb ha
    · obtain ⟨a,ha,he⟩ := mem_image.mp er
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [add_comm, et]
      exact hb ha
  have lower : B.card * (d + 2) ≤ (U ∪ (L ∪ R)).card := by
    rw [card_union_of_disjoint dr, card_union_of_disjoint dlr, hl, hr, Nat.mul_add, Nat.mul_two]
    exact Nat.add_le_add_right hu _
  refine lower.trans (card_le_card ?_)
  intro e he
  rcases mem_union.mp he with eu | ev
  · obtain ⟨x,hx,hex⟩ := mem_biUnion.mp eu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hex
    obtain ⟨hy',hne,hm⟩ := hn x hx y hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb hx,hy'⟩,hne,.inl hm⟩
  rcases mem_union.mp ev with el | er
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp el
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb ha,(ht a ha).1⟩,
      (ht a ha).2.1,.inr (.inl (et a))⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp er
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(ht a ha).1,hb ha⟩,
      (ht a ha).2.1.symm,.inr (.inr (by dsimp; rw [add_comm, et]))⟩

/-- In each prescribed pair of classes the third index is outside the full
classes. At most |T| candidates in a row are lost to the extra points. -/
theorem count_config (A : Finset (ZMod p)) (T : Finset (ZMod m))
    (D : ZMod p → Finset (ZMod p)) (d : ℕ)
    (hd : ∀ a ∈ A, (D a).card = d)
    (hn : ∀ a ∈ A, ∀ b ∈ D a, b ∈ A ∧ a ≠ b ∧ -(a+b) ∉ A)
    (ht : ∀ a ∈ A, dbl a ∈ A ∧ a ≠ dbl a ∧ a ≠ dbl (dbl a)) :
    A.card * m * (d*m - T.card + 2) ≤ arcs (config A T) := by
  let N (x : ZMod (p*m)) :=
    block m (D (proj p m x)) \ T.image (fun t => -(x + incl p m t))
  rw [← card_block m A]
  apply count_rows _ _ N _ (subset_union_left)
  · intro x hx
    have h := le_card_sdiff (T.image (fun t => -(x + incl p m t))) (block m (D (proj p m x)))
    rw [card_block, hd _ (mem_block.mp hx)] at h
    exact (Nat.sub_le_sub_left card_image_le _).trans h
  · intro x hx y hy
    obtain ⟨hy,hnot⟩ := mem_sdiff.mp hy
    obtain ⟨ha,hb,hc⟩ := hn _ (mem_block.mp hx) _ (mem_block.mp hy)
    refine ⟨in_config ha, fun he => hb (congrArg (proj p m) he), ?_⟩
    intro hz
    rcases mem_union.mp hz with hz | hz
    · exact hc (by simpa using hz)
    obtain ⟨t,ht',he⟩ := mem_image.mp hz
    exact hnot (mem_image.mpr ⟨t,ht',by rw [he]; abel⟩)
  · intro x hx
    obtain ⟨ha,hb,hc⟩ := ht _ (mem_block.mp hx)
    exact ⟨in_config (by simpa using ha), fun h => hb (by simpa using congrArg (proj p m) h),
      fun h => hc (by simpa using congrArg (proj p m) h)⟩

end Ordinary
