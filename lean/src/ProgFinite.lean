import ProgIntegral

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh}

def twoDensity (d e : Pulse M) :=
  density M (fullPulse d) (fullPulse e) (H d) (H e)

def testDensity (d : Pulse M) (s : ℕ → ℝ → Prop) :=
  density M (fullPulse d) (tableBit s) (H d) (mangoldtResponse M (tableBit s))

def twoPrime (d e : Pulse M) (R : ℝ) :=
  normalized M (pulseTable d R) (pulseTable e R) (twoDensity d e) R

def testPrime (d : Pulse M) (s : ℕ → ℝ → Prop) (R : ℝ) :=
  normalized M (pulseTable d R) (tableBit s) (testDensity d s) R

theorem two_finite (hm : M.Prime) (hl : 2 < M) (d e : Pulse M) (h : D.z 0 = 1)
    (hd : TableStep M D (pulseTable d (D.z D.N))) (he : TableStep M D (pulseTable e (D.z D.N))) :
    IntegrableOn (twoDensity d e) (Set.Ico 1 (D.z D.N)) ∧
    primePart M D (pulseTable d (D.z D.N)) (pulseTable e (D.z D.N)) = twoPrime d e (D.z D.N) :=
  read_integral hm h (read_pulse hm hl h d hd) (read_pulse hm hl h e he)

theorem test_finite (hm : M.Prime) (hl : 2 < M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (h : D.z 0 = 1) (hd : TableStep M D (pulseTable d (D.z D.N)))
    (hg : TableStep M grid (tableBit s)) (hs : TableStep M D (tableBit s)) :
    IntegrableOn (testDensity d s) (Set.Ico 1 (D.z D.N)) ∧
    primePart M D (pulseTable d (D.z D.N)) (tableBit s) = testPrime d s (D.z D.N) :=
  read_integral hm h (read_pulse hm hl h d hd) (read_test hm h s hg hs)

theorem two_table (hm : M.Prime) (hl : 2 < M) (d e : Pulse M) (h : D.z 0 = 1)
    (hd : TableStep M D (pulseTable d (D.z D.N))) (he : TableStep M D (pulseTable e (D.z D.N))) :
    tableContact M D (pulseTable d (D.z D.N)) (pulseTable e (D.z D.N)) =
      ∫ v in Set.Ico (1:ℝ) (D.z D.N),
        (avg M (fun b => (fullPulse e b v:ℝ) * Hstar d b v) +
         avg M (fun b => (fullPulse d b v:ℝ) * H e b v)) / v^2 :=
  (read_contact hm hl h d (read_pulse hm hl h d hd) (read_pulse hm hl h e he)).2

theorem finite_integrability (hm : M.Prime) (hl : 2 < M) (d e : Pulse M)
    {R : ℝ} (hR : 192 ≤ R) :
    IntegrableOn (twoDensity d e) (Set.Ico 1 R) ∧ ∀ s : ℕ → ℝ → Prop,
      TableStep M grid (tableBit s) → IntegrableOn (testDensity d s) (Set.Ico 1 R) := by
  obtain ⟨D,h0,h1,hd,he,_,hs⟩ := two_pulse_mesh hl d e hR
  subst R
  exact ⟨(two_finite hm hl d e h0 hd he).1,
    fun s hg => (test_finite hm hl d s h0 hd hg (hs _ hg)).1⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms twoDensity
#print axioms testDensity
#print axioms twoPrime
#print axioms testPrime
#print axioms two_finite
#print axioms test_finite
#print axioms two_table
#print axioms finite_integrability
