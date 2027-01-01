import SK1506Link
import SK1506Bundle
import SK1505End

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

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
  {J : Type} [Fintype J] [Nonempty J]


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile
attribute [local instance] additive1501 scalar1501

variable (pr : Finset Nat.Primes) (C : ℝ) (m r power : ℕ)

structure Walk1506 (A B : J → Cell1504 G δ tag I t)
    (first last : J → List (Entry L E)) where
  k : ℕ
  size : k ≤ G^power
  V₀ : ℝ
  a : ℕ → ℕ
  μ : ℕ → L → Multiplier E
  R : ℕ → List (Entry L E)
  x₁ : ℕ → J → List (Entry L E)
  path : ℕ → J → Cell1504 G δ tag I t
  start : path 0 = A
  finish : path k = B
  origin : ∀ j, (x₁ 0 j).Perm (first j)
  result : ∀ j, (x₁ k j).Perm (last j)
  off : ∀ i < k, a i ∉ support1501 pr
  move : ∀ i < k, ∀ j, Added (μ i) (toFrame1505 (path i j)) (toFrame1505 (path (i+1) j))
  sizeBefore : ∀ i < k, ∀ j, Sized (C*(G:ℝ)^r) (toFrame1505 (path i j))
  step : ∀ i < k, Erdos366.RunFactors.Slot G V₀ (a i) (R i) (μ i)
  layout : ∀ i < k, ∀ j, Erdos366.RunFactors.Layout G C m tag t (share d) (a i)
    (fun _ : Unit => x₁ i j) (R i)
  add : ∀ i < k, ∀ j, x₁ (i+1) j = x₁ i j ++ R i

variable (p q : Plan d G)
  (A : Fin p.A → Alphabet d → Cell1504 G δ tag I t)
  (B : Fin q.A → Alphabet d → Cell1504 G δ tag I t)
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (f : Fin q.A × Alphabet d ≃ Alphabet d × J)
  (i : Alphabet d)

def linked1506 : Prop :=
  Nonempty (Walk1506 d pr C m r power (slice1505 d p A e i) (slice1505 d q B f i)
    (entries1502 d (populated1505 d p A) e i) (entries1502 d (populated1505 d q B) f i))

omit [IsGalois ℚ E] in
theorem readWalk1506 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) {D : ℕ}
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I t) (lab : labels tag t) (hd : depth t ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (w : linked1506 d pr C m r power p q A B e f i)
    (g : J → J → 𝓞 E) (u : Alphabet d × J → ℝ) (l : ℕ)
    (hu : ∀ j, 0 ≤ u (i,j) ∧ u (i,j) ≤ testTop G) :
    close1495 Z C D m r power G
      (raw1500 d (populated1505 d p A) e g sys pr l u i)
      (raw1500 d (populated1505 d q B) f g sys pr l u i) := by
  obtain ⟨s⟩ := w
  refine close1506 repr ready (fun n => groupFrame1506 (s.path n)) s.μ s.k
    (fun n hn => batchLink1506 (s.μ n) _ _ (s.move n hn)) ht lab hd centered
    (posShare1502 d) s.a s.V₀ s.R s.x₁ s.step
    (fun n hn => piLayout1506 (s.layout n hn)) s.add
    (fun n hn => groupSized1506 _ (s.sizeBefore n hn)) Finset.univ.toList
    (by simp) (by simp) (support1501 pr) s.off
    (legal1501 E pr l) (channel1501 g pr l (coeff1501 (G:=G) δ))
    (scheduleTop1501 d u i) (bounded1501 d u i hu) Finset.univ.toList
    s.size ?_ ?_
  · rw [s.start]
    exact packetPrice1505 d p A e i g sys pr l u _ _ hd centered (.refl _) s.origin
  · rw [s.finish]
    exact packetPrice1505 d q B f i g sys pr l u _ _ hd centered (.refl _) s.result

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Walk1506
#print axioms Erdos366.Skeleton.Neutral.linked1506
#print axioms Erdos366.Skeleton.Neutral.readWalk1506
