import ProgResponse
import ProgTest
import ProgTablePrime

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y X₀ Y₀ : Profile ℕ} {f g : ℕ → ℝ → ℝ}

def Reads (M : ℕ) (D : Mesh) (X X₀ : Profile ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
  TableStep M D X ∧ ∀ v ∈ Set.Ico (1:ℝ) (D.z D.N),
    tableSample X v = tableSample X₀ v ∧ ∀ b ∈ Ico 1 M, response M D X b v = f b v

def pairWith (M : ℕ) (Y : Profile ℕ) (f : ℕ → ℝ → ℝ) (v : ℝ) :=
  avg M fun b => (Y b v:ℝ) * f b v

def density (M : ℕ) (X Y : Profile ℕ) (f g : ℕ → ℝ → ℝ) (v : ℝ) :=
  (pairWith M Y f v + pairWith M X g v)/v^2

theorem read_pulse (hm : M.Prime) (hl : 2 < M) (h : D.z 0 = 1) (d : Pulse M)
    (hs : TableStep M D (pulseTable d (D.z D.N))) :
    Reads M D (pulseTable d (D.z D.N)) (fullPulse d) (H d) := by
  refine ⟨hs,fun v hv => ⟨?_,fun b hb =>
    response_pulse hm hl h d hb (zero_lt_one.trans_le hv.1) hv.2⟩⟩
  funext a
  rw [tableSample,tableSample,full_agrees d hv.2]

theorem read_test (hm : M.Prime) (h : D.z 0 = 1) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) (hs : TableStep M D (tableBit s)) :
    Reads M D (tableBit s) (tableBit s) (mangoldtResponse M (tableBit s)) :=
  ⟨hs,fun _ hv => ⟨rfl,fun _ hb => response_test hm h s hg hb
    (zero_lt_one.trans_le hv.1) hv.2⟩⟩

theorem Reads.orient (hx : Reads M D X X₀ f) (hy : Reads M D Y Y₀ g)
    {v : ℝ} (hv : v ∈ Set.Ico (1:ℝ) (D.z D.N)) :
    oriented M D X Y v = pairWith M Y₀ f v := by
  change avg M (fun b => tableSample Y v b * response M D X b v) = _
  rw [(hy.2 v hv).1]
  apply avg_ext
  intro b hb
  rw [(hx.2 v hv).2 b hb]
  rfl

theorem Reads.diag (hx : Reads M D X X₀ f) (hy : Reads M D Y Y₀ g)
    {v : ℝ} (hv : v ∈ Set.Ico (1:ℝ) (D.z D.N)) :
    diagonal M X Y v = diagonal M X₀ Y₀ v := by
  change Real.log M * (avg M (fun b => tableSample X v b * tableSample Y v b) -
    avg M (tableSample X v) * avg M (tableSample Y v)) = _
  rw [(hx.2 v hv).1,(hy.2 v hv).1]
  rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms Reads
#print axioms pairWith
#print axioms density
#print axioms read_pulse
#print axioms read_test
#print axioms Reads.orient
#print axioms Reads.diag
