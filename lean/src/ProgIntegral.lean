import ProgStar
import ProgRead

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y X₀ Y₀ : Profile ℕ} {f g : ℕ → ℝ → ℝ}

def normalized (M : ℕ) (X Y : Profile ℕ) (w : ℝ → ℝ) (R : ℝ) :=
  ((tableB M X * tableR M Y + tableB M Y * tableR M X) -
    (∫ v in Set.Ico (1:ℝ) R, w v)) / 2

theorem read_integral (hm : M.Prime) (h : D.z 0 = 1)
    (hx : Reads M D X X₀ f) (hy : Reads M D Y Y₀ g) :
    IntegrableOn (density M X₀ Y₀ f g) (Set.Ico (1:ℝ) (D.z D.N)) ∧
    primePart M D X Y = normalized M X Y (density M X₀ Y₀ f g) (D.z D.N) := by
  have e : Set.EqOn (fun v => (oriented M D X Y v + oriented M D Y X v) / v^2)
      (density M X₀ Y₀ f g) (Set.Ico (1:ℝ) (D.z D.N)) := by
    intro v hv
    simp only [density,hx.orient hy hv,hy.orient hx hv]
  refine ⟨(prime_formula_integrable hm hx.1 hy.1).congr_fun e measurableSet_Ico, ?_⟩
  rw [prime_formula hm h hx.1 hy.1,normalized,setIntegral_congr_fun measurableSet_Ico e]

theorem read_contact (hm : M.Prime) (hl : 2 < M) (h : D.z 0 = 1) (d : Pulse M)
    (hx : Reads M D X (fullPulse d) (H d)) (hy : Reads M D Y Y₀ g) :
    IntegrableOn (density M (fullPulse d) Y₀ (Hstar d) g) (Set.Ico (1:ℝ) (D.z D.N)) ∧
    tableContact M D X Y = ∫ v in Set.Ico (1:ℝ) (D.z D.N), density M (fullPulse d) Y₀
      (Hstar d) g v := by
  have e : Set.EqOn (fun v => (oriented M D X Y v + oriented M D Y X v -
      diagonal M X Y v) / v^2) (density M (fullPulse d) Y₀ (Hstar d) g)
      (Set.Ico (1:ℝ) (D.z D.N)) := by
    intro v hv
    have he : pairWith M Y₀ (Hstar d) v =
        pairWith M Y₀ (H d) v - diagonal M (fullPulse d) Y₀ v :=
      star_average hm hl d Y₀ (zero_lt_one.trans_le hv.1)
    simp only [density,hx.orient hy hv,hy.orient hx hv,hx.diag hy hv,he]
    ring
  exact ⟨(table_formula_integrable hm hx.1 hy.1).congr_fun e measurableSet_Ico,
    (table_formula hm h hx.1 hy.1).trans (setIntegral_congr_fun measurableSet_Ico e)⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms normalized
#print axioms read_integral
#print axioms read_contact
