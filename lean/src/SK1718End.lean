import SK1716End
import SK1717End
import SK1655End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 720000
set_option maxRecDepth 15500
omit [IsGalois ℚ E]
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

open Erdos366.QuotientTerm Erdos366.SingleRuns Erdos366.Paths

theorem floor1718 {H : ℝ} (hH : 0 < H) (p₀ : ℕ → ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (t : List (Move1493Wide d G H)) {W : ℝ}
    (q : Array1497Wide d p₀ t W) (a : Fin q.p.A),
    0 ≤ q.p.floor a ∧ q.p.floor a + H ≤ (G:ℝ)^250 ∧
      q.p.floor a + H/2 + H/(2*(G:ℝ)^2) ≤ q.p.floor a + H := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max H 3))]
    with G high t W q a
  obtain ⟨hh,hg⟩ := max_le_iff.mp high
  have one : 1 ≤ (G:ℝ) := by linarith
  have h₂ := one_le_pow₀ one (n:=2)
  have p₂ : (G:ℝ)^2 ≤ (G:ℝ)^6 := pow_le_pow_right₀ one (by decide)
  have pp : H*(G:ℝ) ≤ (G:ℝ)^6 :=
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (G:ℝ))).trans (by rw [← sq]; exact p₂)
  have zz : H ≤ (G:ℝ)^6 := hh.trans (by simpa only [pow_one] using pow_le_pow_right₀ one (by decide : 1 ≤ 6))
  have pt : 3*(G:ℝ)^6 ≤ (G:ℝ)^250 := by
    refine (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (G:ℝ)^6)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ one (by decide)
  obtain ⟨h₁,h₃⟩ := abs_le.mp (rangeFloor1497Wide d p₀ t q hH a)
  have div : H/(2*(G:ℝ)^2) ≤ H/2 :=
    div_le_div_of_nonneg_left hH.le (by norm_num) (by linarith only [h₂])
  exact ⟨by linarith only [h₁,pp],by linarith only [pt,h₃,pp,zz],by linarith only [div]⟩

theorem budget1718 (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (H : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ G : ℕ in atTop, ∀ (l : ℕ) (q : Factors1493 D₀ pr G) (e ε Δ : ℝ) (savings : U₀ → ℝ),
    let t := restrictTo D₀ q.p (reduced1633 d Y₀)
    let b := H/(2*(G:ℝ)^2)
    let z := (Module.finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)
    let u := fun i : cells229 t U₀ =>
      q.p.out.mass*(b * (q.width l i.1.1 + (Module.finrank ℚ E:ℝ) *
        Real.log (factors (scaledMass D₀) (reserveDepth D₀ p₀ G)
          (reduced1633 d Y₀ i.1.2)) + z) - savings i.1.2)
    (∑ i, savings i) = (Δ / (G:ℝ)^2) / 2 →
    (e+e)/normalizer t ≤ (Fintype.card U₀:ℝ)*(G:ℝ)^(-2:ℝ)/2 →
    (ε+ε)/normalizer t ≤ (Fintype.card (Alphabet d ⊕ Y₀):ℝ)*(G:ℝ)^(-2:ℝ)/2 →
    ((∑ i, u i)+(e+e)+ε)/normalizer t ≤
      b * shiftSlope187 t pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) -
        (Δ/(G:ℝ)^2 - η)/2 := by
  filter_upwards [room1717 d H hη] with G bound l q e ε Δ f t b z u hf he hε
  rw [add_div] at hε
  exact paid1716 d p₀ pr l q H e ε η Δ f hf he (by linarith only [hε]) bound

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.floor1718
#print axioms Erdos366.Skeleton.Neutral.budget1718
