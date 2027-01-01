import R18Grid
import R18Envelope
import R18Monotone
import R18Shift

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Erdos366.Layer OAI.NumberTheory.Beal.Jets NumberField
open Global366 Global366.Jet Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets
open scoped Classical
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ}
    (τ : ι → Layer.Slot p E) (σ : κ → Layer.Slot p E) (t : Layer.Slot p E)
    (q : ι → ℕ) (r : κ → ℕ) (F : Coordinates p E m)
    (b : ι → Fin m → E) (c : κ → Fin m → E)

def rawCost (u : Fin m → Tap p) := volume τ q F (fun i => (u i).val) b

def orderSum {J : Type} [Fintype J] (q : J → ℕ) : ℝ := ∑ i, (q i : ℝ)

/-- The signed local colength, defined using only integral taps and real arithmetic. -/
def signedCost : (Fin m → ℝ) → ℝ := envelope (energy p) (rawCost τ q F b) (orderSum q)

theorem tap_laws (hb : Independent τ b) :
    EnvLaw (energy p) (rawCost τ q F b) (orderSum q) := by
  refine ⟨?_,energy_dense p,?_,?_⟩
  · unfold orderSum
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  · intro u v h
    exact volume_mono τ q F b hb (fun i => (u i).val) (fun i => (v i).val)
      (fun i => (u i).property) (fun i => (v i).property) h
  · intro u z
    exact ⟨fun j => ⟨z.val*(u j).val,mul_ne_zero z.property (u j).property⟩,
      fun j => energy_add p z (u j),common_shift τ q F (fun i => (u i).val)
        (fun i => (u i).property) b hb z.val z.property⟩

theorem signed_laws (hb : Independent τ b) :
    (∀ (u : Fin m → Tilt p), (∀ i, u i ≠ 0) →
      signedCost τ q F b (fun i => nu p (u i)) = volume τ q F u b) ∧
    Monotone (signedCost τ q F b) ∧
    LipschitzWith (orderSum q).toNNReal (signedCost τ q F b) ∧
    Continuous (signedCost τ q F b) ∧
    ∀ (d : Fin m → ℝ) (s : ℝ), signedCost τ q F b (fun j => d j + s) = signedCost τ q F b d + orderSum q * s := by
  have A := tap_laws τ q F b hb
  exact ⟨fun u hu => A.exact_at (fun j => ⟨u j,hu j⟩),A.increasing,A.lipschitz,
    A.lipschitz.continuous,A.translate⟩

theorem signed_unique (hb : Independent τ b) (A : (Fin m → ℝ) → ℝ)
    (ha : ∀ (u : Fin m → Tilt p), (∀ j, u j ≠ 0) →
      A (fun j => nu p (u j)) = volume τ q F u b)
    (hm : Monotone A)
    (ht : ∀ (d : Fin m → ℝ) (s : ℝ), A (fun j => d j + s) = A d + orderSum q * s) :
    A = signedCost τ q F b :=
  (tap_laws τ q F b hb).unique A
    (fun u => ha (fun j => (u j).val) (fun j => (u j).property)) hm ht

variable (o : Away τ t ≃ Away σ t)

/-- The full change of rows at a fixed frequency, for arbitrary signed real
shifts. The same shift vector and inverse coordinate map act on both sides. -/
theorem signed_change (hb : Independent τ b) (hc : Independent σ c)
    (ho : SameOutside τ σ t q r b c o)
    (hq : ∀ i, 0 < localQ τ t q i) (hr : ∀ i, 0 < localQ σ t r i)
    (h : ∀ l, 0 < l → level E (localQ τ t q) l (rowsAt τ t b) =
      level E (localQ σ t r) l (rowsAt σ t c)) :
    (∃ e : Fibre τ t ≃ Fibre σ t, ∀ i, localQ σ t r (e i) = localQ τ t q i) ∧
    ∀ e : Fibre τ t ≃ Fibre σ t, (∀ i, localQ σ t r (e i) = localQ τ t q i) →
      Dmult τ σ t q b c e ≠ 0 ∧ ∀ d : Fin m → ℝ,
      signedCost σ r F c d - signedCost τ q F b d =
        (p.val:ℝ)^(-t.1) * (-Real.log ‖t.2 (Dmult τ σ t q b c e)‖) := by
  have old (u : Fin m → Tap p) := filtered_change τ σ t q r F (fun i => (u i).val)
    b c o (fun i => (u i).property) hb hc ho hq hr h
  let one : Fin m → Tap p := fun _ => ⟨1,one_ne_zero⟩
  refine ⟨(old one).1,?_⟩
  intro e he
  refine ⟨((old one).2 e he).1,?_⟩
  obtain ⟨f,_,hqr,_,_⟩ := join_slots τ σ t q r b c o ho e he
  have eq : orderSum r = orderSum q := by
    rw [← hqr]
    exact (Equiv.sum_comp f (fun j => (r j:ℝ))).symm
  let D := (p.val:ℝ)^(-t.1) * (-Real.log ‖t.2 (Dmult τ σ t q b c e)‖)
  have E' (u : Fin m → Tap p) : rawCost σ r F c u = rawCost τ q F b u + D := by
    exact (sub_eq_iff_eq_add'.mp ((old u).2 e he).2)
  intro d
  unfold signedCost
  rw [eq,(tap_laws τ q F b hb).constant _ D E' d,add_sub_cancel_left]
end
end Erdos366.Flag
