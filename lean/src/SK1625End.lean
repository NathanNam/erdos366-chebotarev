import SK1625Restrict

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

variable (p q : Plan d G)
  (A : Fin p.A → Alphabet d → Cell1504 G δ tag I t)
  (B : Fin q.A → Alphabet d → Cell1504 G δ tag I t)
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (f : Fin q.A × Alphabet d ≃ Alphabet d × J)
  (i : Alphabet d)

set_option maxHeartbeats 890000
omit [IsGalois ℚ E] [Fintype J] [Nonempty J]

theorem project1625 (w : linked1506 d pr C m r power p q A B e f i) (j : J) :
    let a := e.symm (i,j)
    let b := f.symm (i,j)
    linked1506 d pr C m r power (onePlan1625 d p a.1) (onePlan1625 d q b.1)
      (fun _ => A a.1) (fun _ => B b.1) (swap1625 d a.2 i) (swap1625 d b.2 i) i := by
  intro a b
  obtain ⟨v⟩ := w
  refine ⟨⟨v.k,v.size,v.V₀,v.a,v.μ,v.R,(fun n _ => v.x₁ n j),
    (fun n _ => v.path n j),?_,?_,?_,?_,v.off,
    (fun n h _ => v.move n h j),(fun n h _ => v.sizeBefore n h j),v.step,
    (fun n h _ => v.layout n h j),(fun n h _ => v.add n h j)⟩⟩
  · funext z
    change v.path 0 j = A a.1 ((swap1625 d a.2 i).symm (i,z)).2
    rw [v.start,point1625]
    rfl
  · funext z
    change v.path v.k j = B b.1 ((swap1625 d b.2 i).symm (i,z)).2
    rw [v.finish,point1625]
    rfl
  · intro z
    let terms := fun z : Fin 1 × Alphabet d =>
      list1502 G p.κ₀ p.pos (now d p z.2) ++ list1502 G 1 one_pos (p.old a.1)
    change (v.x₁ 0 j).Perm (terms ((swap1625 d a.2 i).symm (i,z)))
    rw [point1625 d a.2 i z]
    exact v.origin j
  · intro z
    let terms := fun z : Fin 1 × Alphabet d =>
      list1502 G q.κ₀ q.pos (now d q z.2) ++ list1502 G 1 one_pos (q.old b.1)
    change (v.x₁ v.k j).Perm (terms ((swap1625 d b.2 i).symm (i,z)))
    rw [point1625 d b.2 i z]
    exact v.result j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.project1625
