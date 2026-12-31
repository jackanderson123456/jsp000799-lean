import Ordinary.Bounds

/-! Erdős 960. The threshold is the smallest natural number of ordinary lines
forcing an ordinary clique of size at least r, subject to no k collinear. -/

namespace Ordinary

open Finset

/-- No collinear subset of size at least k. -/
def General (P : Finset (ℝ × ℝ)) (k : ℕ) : Prop :=
  ∀ B : Finset (ℝ × ℝ), B ⊆ P →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, Col a b c) → B.card < k

theorem NoFour.general {P : Finset (ℝ × ℝ)} {k : ℕ}
    (h : NoFour P) (hk : 4 ≤ k) : General P k := by
  intro B hb hc
  by_contra! hB
  obtain ⟨a,b,c,d,ha,hb',hc',hd,hab,hac,had,hbc,hbd,hcd⟩ :=
    three_lt_card_iff.mp (show 3 < B.card from hk.trans hB)
  exact hcd (h a (hb ha) b (hb hb') c (hb hc') d (hb hd) hab hac hbc had hbd
    (hc a ha b hb' c hc') (hc a ha b hb' d hd))

/-- All joining lines of the selected vertices must be ordinary in the
original set P. -/
def Forces (n r k t : ℕ) : Prop :=
  ∀ P : Finset (ℝ × ℝ), P.card = n → General P k → t ≤ lines P →
    ∃ B : Finset (ℝ × ℝ), B ⊆ P ∧ r ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Ord P x y

private theorem upper (n r k : ℕ) : Forces n r k (n^2/2+1) := by
  classical
  intro P hp _ h
  have hu : lines P ≤ n^2/2 := by
    unfold lines
    refine Nat.div_le_div_right ((card_filter_le _ _).trans ?_)
    rw [card_product, hp, pow_two]
  omega

private theorem exists_threshold (n r k : ℕ) : ∃ t, Forces n r k t :=
  ⟨_,upper n r k⟩

open scoped Classical in
noncomputable def threshold (n r k : ℕ) : ℕ :=
  Nat.find (exists_threshold n r k)

theorem minimum (n r k : ℕ) :
    Forces n r k (threshold n r k) ∧ ∀ t, Forces n r k t → threshold n r k ≤ t := by
  classical
  exact ⟨Nat.find_spec (exists_threshold n r k),
    fun _ ht => Nat.find_min' (exists_threshold n r k) ht⟩

theorem witness {n r k : ℕ} {P : Finset (ℝ × ℝ)}
    (hp : P.card = n) (hg : General P k) (hf : Free P (Ord P) r) :
    lines P < threshold n r k := by
  by_contra! h
  obtain ⟨B,hb,hr,he⟩ := (minimum n r k).1 P hp hg h
  exact (hf B hb he).not_ge hr

/-- The full range of the quadratic-order answer. In particular, the least
forcing threshold cannot be subquadratic. -/
theorem erdos960 (n r k : ℕ) (hn : 72 ≤ n) (hr : 3 ≤ r) (hk : 4 ≤ k) :
    n^2 < 20 * threshold n r k ∧ threshold n r k ≤ n^2/2+1 := by
  obtain ⟨P,hp,hg,hf,h⟩ := triangle_free n (by omega)
  have he := witness hp (hg.general hk) (hf.mono hr)
  refine ⟨?_,(minimum n r k).2 _ (upper n r k)⟩
  nlinarith

/-- A better uniform coefficient for all r ≥ 4. -/
theorem improved (n r k : ℕ) (hn : 25 ≤ n) (hr : 4 ≤ r) (hk : 4 ≤ k) :
    4*n^2 + 23*n + 23 ≤ 23 * threshold n r k + 363 := by
  obtain ⟨P,hp,hg,hf,h⟩ := four_free n hn
  have he := witness hp (hg.general hk) (hf.mono hr)
  omega

/-- An additional improvement on the whole progression 9 ∣ n. -/
theorem multiples (n r k : ℕ) (hn : 0 < n) (hd : 9 ∣ n) (hr : 4 ≤ r) (hk : 4 ≤ k) :
    2*n^2 + 9*n + 9 ≤ 9 * threshold n r k := by
  obtain ⟨P,hp,hg,hf,h⟩ := nine_dvd n hn hd
  have he := witness hp (hg.general hk) (hf.mono hr)
  omega

end Ordinary
