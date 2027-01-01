import SK1634Actual
import SK1633End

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


open Erdos366.QuotientTerm Global366.GainLink.Packet Erdos366.PacketCosts
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "F₀" => Alphabet d ⊕ Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem three1634 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    (q : ∀ G : ℕ, Fin (G^2) → Plan D₀ G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
       (t : List (Move1493Wide D₀ G cap)), sharpRun1552 D₀ sys p₀ pr cap Z C shape current K r ∧
        t.length < G ∧ ∀ j, q G j = (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)
    {H ε : ℝ} (hH : 0 < H) (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (j : Fin (G^2)) (l : ℕ), l ≤ 2*G^40 →
      let u := restrictTo D₀ (q G j) (spare1595 d Y₀)
      let v := restrictTo D₀ (q G j) (reduced1633 d Y₀)
      let y := restrictTo D₀ (q G j) (spare1595 d Y₀ ∘ Sum.inr)
      let b := H/(2*(G:ℝ)^2)
      let m := Fintype.card (Current d)
      let D := reserveDepth d p₀ G
      |increment u sys pr l (1 : Matrix F₀ F₀ (𝓞 E)) (fun _ => H/2) -
        H/2 * shiftSlope187 u pr l m D| ≤ ε ∧
      |increment (shiftObs187 v (H/2)) sys pr l (1 : Matrix U₀ U₀ (𝓞 E)) (fun _ => b) -
        b * shiftSlope187 v pr l m D| ≤ ε ∧
      |increment y sys pr l (1 : Matrix Y₀ Y₀ (𝓞 E)) (fun _ => H) -
        H * shiftSlope187 y pr l 0 D| ≤ ε := by
  filter_upwards [actual1634 D₀ sys p₀ pr cap Z C shape current hp hc rep hC K q live (I:=F₀) H he,
    actual1634 D₀ sys p₀ pr cap Z C shape current hp hc rep hC K q live (I:=U₀) H he,
    actual1634 D₀ sys p₀ pr cap Z C shape current hp hc rep hC K q live (I:=Y₀) H he,
    eventually_ge_atTop 1] with G full part aux hg j l hl
  intro u v y b m D
  have hg' : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  have hb : b ≤ H := by
    unfold b
    exact div_le_self hH.le (by nlinarith)
  have hz : |(0:ℝ)| ≤ H := by rw [abs_zero];exact hH.le
  have h₁ := full j (spare1595 d Y₀) l hl 0 (H/2) hz (by positivity) (by linarith)
  have h₂ := part j (reduced1633 d Y₀) l hl (H/2) b
    (by rw [abs_of_pos (by positivity)];linarith) (by unfold b;positivity) hb
  have h₃ := aux j (spare1595 d Y₀ ∘ Sum.inr) l hl 0 H hz hH.le le_rfl
  simp only [zero1634,fullCount1633,reducedCount1633,extraCount1633] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.three1634
