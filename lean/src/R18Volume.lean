import R18Image
import R18Clearing

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι κ : Type} {m n : ℕ}
variable [IsGalois ℚ E] (τ : ι → Layer.Slot p E) (σ : κ → Layer.Slot p E)
    (q : ι → ℕ) (r : κ → ℕ)
    (F : Coordinates p E m) (G : Coordinates p E n)
variable {a : ι → Fin m → E} {c : κ → Fin m → E} {b : κ → Fin n → E}
    (C : Clearing p (triangle a c b))
variable [Fintype κ]

/-- L of the second diagonal after clearing the entire rows, including
the cross coefficients. It does not depend on the shifts. -/
def threshold := volume σ r G (fun _ => 1) (fun j => (bottom C).scale j • b j)

variable [Fintype ι]

theorem add_volume (ha : Independent τ a) (hb : Independent σ b)
    (u : Fin m → Tilt p) (v : Fin n → Tilt p) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (h0 : ∀ i, threshold σ r G C ≤ nu p (u i))
    (hgap : ∀ i j, threshold σ r G C + nu p (v j) ≤ nu p (u i)) :
    volume (Sum.elim τ σ) (Sum.elim q r) (diagonal F G) (Fin.append u v) (triangle a c b) =
      volume τ q F u a + volume σ r G v b := by
  classical
  let ρ := Sum.elim τ σ
  let k := Sum.elim q r
  let H := diagonal F G
  let w := Fin.append u v
  have hw : ∀ i, w i ≠ 0 := each (P := fun x => x ≠ 0) u v hu hv
  have hN := independent τ σ a c b ha hb
  have hL := (cleared_pivots τ F u hu ha (top C)).filtration q
  have hM := (cleared_pivots σ G v hv hb (bottom C)).filtration r
  have hs := image_split τ σ q r F G u v (top C).lift (crossRows C) (bottom C).lift
    hu hv _ (scaled_independent C σ hb) (bottom C).rep h0 hgap
  have he : colength ρ (corrected C.lift H w) k =
      colength τ (corrected (top C).lift F u) q + colength σ (corrected (bottom C).lift G v) r := by
    rw [reassemble C]
    exact add_colength τ σ ρ q r k _ _ _ (targetPair τ σ q r) hs hL hM
  have hq := split_charge C τ σ q r
  rw [clear_rows ρ k H w hw _ hN C,clear_rows τ q F u hu _ ha (top C),
    clear_rows σ r G v hv _ hb (bottom C),he]
  unfold Flag.charge at hq
  rw [hq]
  ring

end
end Erdos366.Split
