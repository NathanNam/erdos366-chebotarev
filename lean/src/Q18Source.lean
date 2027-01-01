import Q18ValSource
import Q18PathMatch
import Q18PathVolume
import Q18Merge

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Erdos366.Layer
open OAI.NumberTheory.Beal.Jets
open Global366 Global366.Jet Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets
open scoped Classical

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ}
    (τ : ι → Layer.Slot p E) (σ : κ → Layer.Slot p E) (t : Layer.Slot p E)
    (q : ι → ℕ) (r : κ → ℕ) (F : Coordinates p E m) (u : Fin m → Tilt p)

/-- At fixed labels the other slots are retained, including their interactions
with the changed slot through the common input. -/
theorem aligned_change (hu : ∀ j, u j ≠ 0)
    (b c : ι → Fin m → E) (hb : Independent τ b) (ho : off τ t b c)
    (h : Moves E (localQ τ t q) (rowsAt τ t b) (rowsAt τ t c)) :
    volume τ q F u c = volume τ q F u b + increment t
      (multDet E (localQ τ t q) (rowsAt τ t b) (rowsAt τ t c)) :=
  via_slot τ t q (volume τ q F u) (replacement τ q F u hu) b c hb ho h

variable (b : ι → Fin m → E) (c : κ → Fin m → E)

def Dmult (e : Fibre τ t ≃ Fibre σ t) :=
  multDet E (localQ τ t q) (rowsAt τ t b) (rowsAt σ t c ∘ e)

variable (o : Away τ t ≃ Away σ t)

/-- Spectral 7722–7731 for finite lists at one frequency with nonnegative
value-group shifts. Arbitrary E-valued rows. The orders at the altered
slot are positive. Other slots and the two index types may be arbitrary.
Every order-matching of the two bases gives the same valuation. -/
theorem filtered_change (hu : ∀ j, u j ≠ 0)
    (hb : Independent τ b) (hc : Independent σ c)
    (ho : SameOutside τ σ t q r b c o)
    (hq : ∀ i, 0 < localQ τ t q i) (hr : ∀ i, 0 < localQ σ t r i)
    (h : ∀ l, 0 < l → level E (localQ τ t q) l (rowsAt τ t b) =
      level E (localQ σ t r) l (rowsAt σ t c)) :
    (∃ e : Fibre τ t ≃ Fibre σ t, ∀ i, localQ σ t r (e i) = localQ τ t q i) ∧
    ∀ e : Fibre τ t ≃ Fibre σ t, (∀ i, localQ σ t r (e i) = localQ τ t q i) →
      Dmult τ σ t q b c e ≠ 0 ∧
      volume σ r F u c - volume τ q F u b =
        (p.val:ℝ)^(-t.1) * (-Real.log ‖t.2 (Dmult τ σ t q b c e)‖) := by
  have ha := local_independent τ t b hb
  have hz := local_independent σ t c hc
  constructor
  · obtain ⟨e,he,_⟩ := match_levels _ _ _ _ hq hr ha hz h
    exact ⟨e,he⟩
  intro e he
  have a := align_levels _ _ _ _ hq hr ha hz h e he
  refine ⟨multDet_ne _ _ _ a,?_⟩
  obtain ⟨f,hs,hqf,heq,hrows⟩ := join_slots τ σ t q r b c o ho e he
  have tr := volume_reindex f σ r F u c hu hc
  rw [hs,hqf] at tr
  rw [← hrows] at a
  have eq := aligned_change τ t q F u hu b (c ∘ f) hb heq a
  rw [hrows,tr] at eq
  rw [eq,add_sub_cancel_left]
  rfl
end
end Erdos366.Flag
