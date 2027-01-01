import SK1503Sum
import SK1503Floor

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
variable (p : Plan d G) {J : Type} [Fintype J] 
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (g : J → J → 𝓞 E)
  (pr : Finset Nat.Primes) (l : ℕ) (u : Alphabet d × J → ℝ) (i : Alphabet d)
  {δ : 𝓞 E} (C : Fin (batch G) → Extension (batch G) δ →ₗ[𝓞 E] 𝓞 E)
  (z : points1499 d p e i → J → Extension (batch G) δ)
  (h : ∀ j b w, C b (z w j) = (atom1499 d p e i j).value b (w j))


variable {β : Type} (t : Tree β Unit)
    (b : ∀ j, Family (atom1499 d p e i j).Ω)

def phase1503 (E : Type) [Field E] [NumberField E] (t : Tree β Unit) (G : ℕ) :=
  Erdos366.TwoCuts.expense (Erdos366.PacketFamily.Coord E G) t (Erdos366.ShadowGate.cap t G) (Erdos366.ShadowGate.slack G)

def bodies1503 : Family (points1499 d p e i) :=
  fun P => ∑ j, (b j P).comap (fun x : points1499 d p e i => x j)

omit [IsGalois ℚ E] in
theorem background1503
    (hc : ∀ j, extends1503 (atom1499 d p e i j).taps (b j) (phase1503 E t G))
    (hz : (small1499 d p e i).Typed (rootSector t) z) :
    Offers t (small1499 d p e i) (bodies1503 d p e i b) z (bkg1500 d p e i) := by
  refine ⟨floorTaps1503 d p e i,?_⟩
  intro Λ V _ g t₀ l₀
  let codes : ∀ a, Table E (small1499 d p e i) (rootSector t) (g a ∘ z) := fun a =>
    Classical.choice (table_exists E (hz.post (g a)))
  refine ⟨codes,taps_list codes t₀ l₀,?_⟩
  intro v κ L₀ m
  obtain ⟨w,r,cov⟩ := sumReal1503 (fun j => (atom1499 d p e i j).env)
    (fun j => (atom1499 d p e i j).taps) b (fun _ => phase1503 E t G)
    (fun j x => x j) (B := small1499 d p e i)
    (fun a _ _ _ h₀ => h₀ a) hc Finset.univ L₀
  have hr : ((bkg1500 d p e i).read L₀).Realizes (fun k => w (L₀.series.lab k)) := by
    rw [floorRead1503]; exact r
  exact body_mixed hr (cov _ rfl (fun _ => holds_tap)) le_rfl codes g t₀ l₀ (fun _ => z)
    (fun _ _ _ _ _ => Iff.rfl) m

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phase1503
#print axioms Erdos366.Skeleton.Neutral.bodies1503
#print axioms Erdos366.Skeleton.Neutral.background1503
