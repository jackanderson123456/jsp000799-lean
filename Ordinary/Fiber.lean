import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

/-! The fibers of reduction modulo p in the cyclic group of order p*m.
Multiplication by p identifies the cyclic group of order m with the kernel,
without any coprimality assumption on p and m. -/

namespace Ordinary

variable {p m : ℕ} [NeZero p] [NeZero m]

/-- Reduction modulo p. -/
def proj (p m : ℕ) [NeZero p] [NeZero m] : ZMod (p * m) →+* ZMod p :=
  ZMod.castHom (dvd_mul_right p m) (ZMod p)

/-- Multiplication by p on representatives modulo m. -/
def incl (p m : ℕ) [NeZero p] [NeZero m] : ZMod m →+ ZMod (p * m) where
  toFun x := ((p * x.val : ℕ) : ZMod (p * m))
  map_zero' := by simp
  map_add' := by
    intro x y
    rw [ZMod.val_add, ← Nat.mul_mod_mul_left, ZMod.natCast_mod, Nat.mul_add, Nat.cast_add]

theorem incl_inj (p m : ℕ) [NeZero p] [NeZero m] : Function.Injective (incl p m) := by
  have hv (x : ZMod m) : (incl p m x).val = p * x.val :=
    ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos p))
  intro x y h
  have he := congrArg ZMod.val h
  rw [hv, hv] at he
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_left (NeZero.pos p) he)

@[simp] theorem proj_incl (x : ZMod m) : proj p m (incl p m x) = 0 := by
  change proj p m ((p * x.val : ℕ) : ZMod (p * m)) = 0
  rw [map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right p _)

theorem mem_kernel {x : ZMod (p * m)} (h : proj p m x = 0) : ∃ y, incl p m y = x := by
  have hd : p ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (proj p m), ZMod.natCast_zmod_val]
    exact h
  obtain ⟨k, hk⟩ := hd
  have hklt : k < m := Nat.lt_of_mul_lt_mul_left (a := p) (by rw [← hk]; exact x.val_lt)
  refine ⟨k, ?_⟩
  change ((p * (k : ZMod m).val : ℕ) : ZMod (p * m)) = x
  rw [ZMod.val_cast_of_lt hklt, ← hk, ZMod.natCast_zmod_val]

/-- All residues modulo p*m reducing to a fixed residue a modulo p. -/
def fiber (m : ℕ) [NeZero m] (a : ZMod p) : Finset (ZMod (p * m)) :=
  Finset.univ.filter (fun x => proj p m x = a)

@[simp] theorem mem_fiber {x : ZMod (p * m)} {a : ZMod p} :
    x ∈ fiber m a ↔ proj p m x = a := by
  simp [fiber]

@[simp] theorem card_fiber (m : ℕ) [NeZero m] (a : ZMod p) : (fiber m a).card = m := by
  let b : ZMod (p * m) := a.val
  have hb : proj p m b = a := by
    dsimp only [b]
    rw [map_natCast, ZMod.natCast_zmod_val]
  calc
    _ = (Finset.univ : Finset (ZMod m)).card := by
      symm
      refine Finset.card_bij (fun y _ => incl p m y + b) ?_ ?_ ?_
      · intro y _
        rw [mem_fiber, map_add, proj_incl, hb, zero_add]
      · intro x _ y _ h
        exact incl_inj p m (add_right_cancel h)
      · intro x hx
        have hz : proj p m (x - b) = 0 := by rw [map_sub, mem_fiber.mp hx, hb, sub_self]
        obtain ⟨y, hy⟩ := mem_kernel hz
        exact ⟨y, Finset.mem_univ y, by rw [hy, sub_add_cancel]⟩
    _ = m := by rw [Finset.card_univ, ZMod.card]

end Ordinary
