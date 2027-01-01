import SK1501Pair
import SK1501Modular
import SK1501Plain
import SK1501Coeff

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


open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

open Erdos366.LinearGate
attribute [local instance] additive1501 scalar1501
variable (p : Plan d G) {J : Type} [Fintype J] 
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (g : J → J → 𝓞 E)
  (pr : Finset Nat.Primes) (l : ℕ) (u : Alphabet d × J → ℝ) (i : Alphabet d)
  {δ : 𝓞 E} (C : Fin (batch G) → Extension (batch G) δ →ₗ[𝓞 E] 𝓞 E)
  (z : points1499 d p e i → J → Extension (batch G) δ)
  (h : ∀ j b w, C b (z w j) = (atom1499 d p e i j).value b (w j))


abbrev ports1501 (J : Type) (G : ℕ) :=
  (J × Fin (batch G)) ⊕ (J × Fin (batch G))

def channel1501 := observe1501 (prefixMap1501 pr l C)
  (fun k : J × Fin (batch G) => plain1501 g C k.1 k.2)

def scheduleTop1501 : ports1501 J G → ℝ :=
  Sum.elim (fun _ => (G:ℝ)^250) (fun k => u (i,k.1))

def coding1501 (a : ports1501 J G) :
    Table E (small1499 d p e i) p.out ((channel1501 g pr l C a).toAddMonoidHom ∘ z) :=
  tables1501 (prefixMap1501 pr l C) (fun k => plain1501 g C k.1 k.2) z
    (prefixTable1501 d p e pr l C i z h) (fun k => plainTable1501 d p e g i C z h k.1 k.2) a

def requests1501 (a : Alphabet d) : Test E (small1499 d p e a) :=
  ∑ j, atomPull1499 d p e a j (pieceMarkers228 d p (e.symm (a,j)).1 (e.symm (a,j)).2)

omit [Fintype J] in
theorem legal1501 (E : Type) [Field E] [NumberField E] (pr : Finset Nat.Primes)
    (l : ℕ) (a : ports1501 J G) :
    Output E (support1501 pr) (target1501 (residue1501 E pr l) (𝓞 E) a) :=
  supported1501 _ (prefixOutput1501 E pr l) (output_literal E _) a

omit [IsGalois ℚ E] [Fintype J] in
theorem bounded1501 (hu : ∀ j, 0 ≤ u (i,j) ∧ u (i,j) ≤ testTop G) (a : ports1501 J G) :
    0 ≤ scheduleTop1501 d u i a ∧ scheduleTop1501 d u i a ≤ testTop G := by
  cases a with
  | inl _ => exact ⟨by change 0 ≤ (G:ℝ)^250; positivity,le_rfl⟩
  | inr j => exact hu j.1

omit [IsGalois ℚ E] in
theorem allRead1501 {v : FinPlace E} {κ : ℝ} (L₀ : ScaledModel v κ) :
    (tapList (coding1501 d p e g pr l i C z h) (scheduleTop1501 d u i)
      Finset.univ.toList + requests1501 d p e i).read L₀ =
    (signals1500 d p e g pr l u i).read L₀ := by
  have H := schedule1501 (prefixMap1501 pr l C)
    (fun k : J × Fin (batch G) => plain1501 g C k.1 k.2) z
    (prefixTable1501 d p e pr l C i z h)
    (fun k => plainTable1501 d p e g i C z h k.1 k.2)
    (fun _ => (G:ℝ)^250) (fun k => u (i,k.1))
  have H₁ := H.trans (congrArg₂ (· + ·) (prefixTests1501 d p e pr l C i z h)
    (Fintype.sum_prod_type (fun k : J × Fin (batch G) =>
      (plainTable1501 d p e g i C z h k.1 k.2).test (u (i,k.1)))))
  have H₂ :
      (∑ j, ∑ b, (plainTable1501 d p e g i C z h j b).test (u (i,j))).read L₀ =
        (localRows1499 d p e g u i).read L₀ := by
    simp only [localRows1499,Test.read_sum]
    exact Finset.sup_congr rfl fun j _ => Finset.sup_congr rfl fun b _ =>
      plainRead1501 d p e g i C z h j b _ L₀ (u (i,j))
  refine (congrArg (fun X => Test.read L₀ (X + requests1501 d p e i)) H₁).trans ?_
  unfold signals1500 requests1501
  simp only [Test.read_add]
  rw [H₂]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ports1501
#print axioms Erdos366.Skeleton.Neutral.channel1501
#print axioms Erdos366.Skeleton.Neutral.scheduleTop1501
#print axioms Erdos366.Skeleton.Neutral.coding1501
#print axioms Erdos366.Skeleton.Neutral.requests1501
#print axioms Erdos366.Skeleton.Neutral.legal1501
#print axioms Erdos366.Skeleton.Neutral.bounded1501
#print axioms Erdos366.Skeleton.Neutral.allRead1501
