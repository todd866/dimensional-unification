import DimensionalUnification.S6b_IsotropyFromSync

/-!
# Three index slots, from a registration between two holders

`S6b.nine_fourths_of_sync` reads histories `Fin 3 → ZMod n`: the `3` is built into its types. Here
it is counted. Two counts are kept apart:

* **legs**: the parties of one registration. `Registration` names them: two holders (`some h`,
  `Fintype.card H = 2`) and the one record (`none`), so `2 + 1` legs. This is a NAMED HYPOTHESIS,
  not derived from premises 0 and 6, and nothing about bilinear maps or rank-one terms is used.
* **slots**: the index slots of a history, what `S6b` needs (`W = n^m`). The bridge from legs to
  slots is NAMED too: each slot is passed between exactly two legs (`pair`), and two slots read by
  the same legs are one slot (`bundled`). So a slot is a pair of legs, and there are at most
  `choose 3 2 = 3` (`card_eq_three`, upper half).

The lower half is where the content is. A record that merges (two histories, one record) needs a
slot the record does not read (`summed_slot`): with the record reading every slot nothing merges.
That slot is the holders' pair; the record reading each holder (`each_holder`) gives the two
holder-record pairs. All three pairs occur, so `m = 3`, and `nine_fourths_of_registration` then
gives `w = 9/4` and three directions through `S6b.routeB_of_sync`.

**Not derived, and trivial where said.** Once the legs are `2 + 1` and a slot is a pair of legs, the
count is the number of edges of a triangle: the upper bound is that count. `d = m` (one direction
per slot) stays built into `S6b`. Nothing ties `S6b`'s phase readout `φ` to the record legs here:
the two share `n` and the slot count only (and `S6b.witness` reads every slot partly, so its `φ` is
not the product readout). No metric, position or clock appears.
-/

namespace DimensionalUnification.ThreeSlots

open Finset DimensionalUnification.S6b

/-- **NAMED HYPOTHESIS** (one registration). Legs `Option H`: `none` is the record, `some h` the
holder `h`; `reads i` is the set of legs that carry slot `i`; histories are `ι → ZMod n`. -/
structure Registration (H ι : Type*) [Fintype H] (n : ℕ) where
  reads : ι → Finset (Option H)
  /-- A registration is between two holders. -/
  two_holders : Fintype.card H = 2
  /-- Legs to slots: a slot is passed between exactly two legs. -/
  pair : ∀ i, (reads i).card = 2
  /-- Legs to slots: slots carried by the same legs are one slot. -/
  bundled : Function.Injective reads
  /-- The record reads each holder (premise 6: mutual registration). -/
  each_holder : ∀ h, ∃ i, some h ∈ reads i ∧ none ∈ reads i
  /-- The record merges: two histories leave the same record. -/
  merges : ∃ x y : ι → ZMod n, x ≠ y ∧ ∀ i, none ∈ reads i → x i = y i

variable {H ι : Type*} [Fintype H] {n : ℕ}

/-- **THEOREM** (lower bound's source). A merging record leaves a slot it does not read: if the
record reads every slot, the readout separates. -/
theorem Registration.summed_slot (J : Registration H ι n) : ∃ i, none ∉ J.reads i := by
  obtain ⟨x, y, hxy, h⟩ := J.merges
  by_contra hall
  simp only [not_exists, not_not] at hall
  exact hxy (funext fun i => h i (hall i))

/-- **THEOREM** (`m = 3`). A registration between two holders has exactly three index slots. -/
theorem Registration.card_eq_three [DecidableEq H] [Fintype ι] (J : Registration H ι n) :
    Fintype.card ι = 3 := by
  refine le_antisymm ?_ ?_
  · have := card_le_card_of_injOn J.reads (s := univ)
      (t := (univ : Finset (Option H)).powersetCard 2)
      (fun i _ => by simp [mem_powersetCard, J.pair i]) J.bundled.injOn
    simpa [card_powersetCard, J.two_holders] using this
  · classical
    obtain ⟨h₀, h₁, hne, -⟩ := card_eq_two.1 (by rw [card_univ, J.two_holders] :
      (univ : Finset H).card = 2)
    obtain ⟨k, hk⟩ := J.summed_slot
    obtain ⟨i₀, a₀, b₀⟩ := J.each_holder h₀
    obtain ⟨i₁, a₁, b₁⟩ := J.each_holder h₁
    have h01 : i₀ ≠ i₁ := by
      rintro rfl
      have hsub : ({none, some h₀, some h₁} : Finset (Option H)) ⊆ J.reads i₀ := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have := card_le_card hsub
      rw [J.pair, card_insert_of_notMem (by simp), card_pair (by simpa using hne)] at this
      omega
    have hk0 : k ≠ i₀ := by rintro rfl; exact hk b₀
    have hk1 : k ≠ i₁ := by rintro rfl; exact hk b₁
    calc 3 = ({k, i₀, i₁} : Finset ι).card := by
          rw [card_insert_of_notMem (by simp [hk0, hk1]), card_pair h01]
      _ ≤ Fintype.card ι := card_le_univ _

/-- **THEOREM** (slots and `9/4` together). With `Registration` for the job's slots and `S6b`'s
synchronisation and `SeparationsShared` for its readout, the slot count is `3`, `w = 9/4`, and
Route B's matching dimension is the number of slots. -/
theorem nine_fourths_of_registration [DecidableEq H] [Fintype ι] {m : ℕ} [NeZero n]
    (J : Registration H ι n) (hm : Fintype.card ι = m) (hn : 1 < n)
    {L : Fin m → ℕ} [∀ X, NeZero (L X)] (φ : (Fin m → ZMod n) → Phase L) {ζ : Fin m → ℂ}
    (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hsync : ∀ c ∈ univ.image φ, ∀ X,
      Separates (ζ X) (L X) (univ.filter (φ · = c)).card ∧
        NoWinding (ζ X) (univ.filter (φ · = c)).card)
    {r : Phase L} (hr : r ∈ univ.image φ)
    (hsh : SeparationsShared (univ.image φ : Set (Phase L)) (univ.filter (φ · = r)).card) :
    m = 3 ∧ Real.logb n (univ.image φ).card = 9 / 4 ∧
      (m : ℝ) = Real.logb n (univ.image φ).card / (m - Real.logb n (univ.image φ).card) := by
  have h3 : m = 3 := hm.symm.trans J.card_eq_three
  obtain ⟨hw, hd⟩ := routeB_of_sync (by omega) hn φ hζ hsync hr hsh
  subst h3
  refine ⟨rfl, ?_, hd⟩
  rw [hw]
  norm_num

/-- **THEOREM** (witness). `Registration` holds for every `n > 1`: slots `(holders, holder 0 and
record, holder 1 and record)`. It constrains only the slots, `S6b`'s hypotheses only `φ`, so with
`S6b.witness` (`n = s⁴`) every hypothesis of `nine_fourths_of_registration` holds at once. -/
theorem witness (hn : 1 < n) : Nonempty (Registration Bool (Fin 3) n) := by
  have : Fact (1 < n) := ⟨hn⟩
  refine ⟨{ reads := ![{some false, some true}, {some false, none}, {some true, none}]
            two_holders := rfl, pair := by decide, bundled := by decide, each_holder := by decide
            merges := ⟨0, Pi.single 0 1, fun h => ?_, fun i hi => ?_⟩ }⟩
  · simpa using congrFun h 0
  · fin_cases i <;> simp_all

end DimensionalUnification.ThreeSlots

#print axioms DimensionalUnification.ThreeSlots.Registration.summed_slot
#print axioms DimensionalUnification.ThreeSlots.Registration.card_eq_three
#print axioms DimensionalUnification.ThreeSlots.nine_fourths_of_registration
#print axioms DimensionalUnification.ThreeSlots.witness
