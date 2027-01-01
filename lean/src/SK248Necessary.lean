import SK248Global
import SK248Inverse

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- Existence of a scalar row already forces this numerical lower
bound on the given band. No height or rounding loss is incurred. -/
theorem necessary248 {η ρ : ℝ} {j : ℕ} (hr : 1 < ρ)
    (h : atBand d T D (some i) σ η ρ j) :
    ρ^j * (delta d (some i) - η) ≤ poleSum183 d D i σ (ρ^j) ρ := by
  obtain ⟨b,hb⟩ := h
  let l : Idx n (some i) := (0 : Fin 1)
  have ha : b l l ≠ 0 := by
    intro hz
    apply b.ne_zero l
    funext a
    have e : a = l := Subsingleton.elim (α := Fin 1) a l
    rw [e]
    exact hz
  have hh := global248 _ (poleMean183 d D i σ (ρ^j) ρ) _ ha
    (fun v => inverse248 d T D i σ (pow_pos (zero_lt_one.trans hr) _) hr v
      (b l) ((hb l).1 _ ⟨v,rfl⟩)) (fun τ => (hb l).2 τ l)
  linarith only [hh]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.necessary248
