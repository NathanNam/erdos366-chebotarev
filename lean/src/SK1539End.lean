import SK1539Columns
import SK1538End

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

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile

open Global366.GainLink.Packet

variable (p₀ : ℕ → ℕ) {cap W : ℝ}
    (q r : Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) W)
    (A : Fin q.p.A → Alphabet d → Cell1504 G δ tag I tree)
    (B : Fin r.p.A → Alphabet d → Cell1504 G δ tag I tree)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

omit [IsGalois ℚ E] in
theorem split1539 {m : ℕ} (e₀ : Fin q.p.A ≃ Fin m) (l : ℕ) :
    let p := (active1507Wide d p₀ [] q A).p
    let e := (Equiv.prodCongr e₀ (Equiv.refl (Alphabet d))).trans (Equiv.prodComm _ _)
    let g := (1 : Matrix (Fin m) (Fin m) (𝓞 E))
    price1493 d sys pr (asFactors1497Wide d p₀ pr [] (active1507Wide d p₀ [] q A))
      (reserveRows187 d) 0 l =
      (∑ i, raw1500 d p e g sys pr l (fun _ => (G:ℝ)^6) i) -
        (Count d:ℝ) * prefix1500 E pr l G := by
  intro p e g
  have hm : p.mix = 1 := emptyMix1539 d p₀ (assigned1507Wide d p₀ [] q A)
  have hid (a b : Fin q.p.A) : (1 : Matrix (Fin q.p.A) (Fin q.p.A) (𝓞 E)) a b =
      g (e₀ a) (e₀ b) := by
    simp [g,Matrix.one_apply]
  have hr : reads1498 (XZ d p) (reserveRows187 d) (reserveOrder187 d).symm e g := by
    apply block1498
    rintro ⟨a,i⟩ ⟨b,j⟩
    change p.mix a b * reserveRows187 d ((reserveOrder187 d).symm i) j =
      if i = j then g (e₀ a) (e₀ b) else 0
    rw [hm]
    change (1 : Matrix (Fin q.p.A) (Fin q.p.A) (𝓞 E)) a b *
        (if reserveOrder187 d ((reserveOrder187 d).symm i) = j then 1 else 0) = _
    rw [Equiv.apply_symm_apply]
    by_cases hij : i = j
    · rw [ite_eq_left hij,ite_eq_left hij,mul_one]
      exact hid a b
    · rw [ite_eq_right hij,ite_eq_right hij,mul_zero]
  have hu : atDepth1499 d p e 0 = (fun _ => (G:ℝ)^6) := by
    funext z
    exact (add_zero _).trans (emptyFloor1538 d p₀ (active1507Wide d p₀ [] q A) _)
  rw [← hu]
  exact decompose1500 d p e g _ 0 sys pr l hr

omit [IsGalois ℚ E] in
theorem firstBills1539 {v : FinPlace E} {Z : ScaledModel v 0}
    {C : ℝ} {D m s k : ℕ} (repr : Represents sys Z)
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hG : (G:ℝ)^6 ≤ testTop G)
    (h : q.p.A = r.p.A)
    (a : ∀ i, linked1506 d pr C m s k (prime1498Wide d p₀ [] q).p
      (prime1498Wide d p₀ [] r).p A B (Equiv.prodComm _ _)
      ((Equiv.prodCongr (finCongr h.symm) (Equiv.refl _)).trans (Equiv.prodComm _ _)) i) :
    priced1495 d sys pr (asFactors1497Wide d p₀ pr [] (active1507Wide d p₀ [] q A))
      (asFactors1497Wide d p₀ pr [] (active1507Wide d p₀ [] r B)) (reserveRows187 d) 0 Z C D m s k := by
  let : Nonempty (Fin q.p.A) := ⟨⟨0,q.p.many⟩⟩
  let e := Equiv.prodComm (Fin q.p.A) (Alphabet d)
  let f := (Equiv.prodCongr (finCongr h.symm) (Equiv.refl (Alphabet d))).trans
    (Equiv.prodComm _ _)
  let g := (1 : Matrix (Fin q.p.A) (Fin q.p.A) (𝓞 E))
  let u := fun _ : Alphabet d × Fin q.p.A => (G:ℝ)^6
  intro l
  refine ⟨raw1500 d (active1507Wide d p₀ [] q A).p e g sys pr (l.val+1) u,
          raw1500 d (active1507Wide d p₀ [] r B).p f g sys pr (l.val+1) u,
          (Count d:ℝ)*prefix1500 E pr (l.val+1) G,?_,?_,?_⟩
  · intro i
    exact readWalk1506 d pr C m s k (prime1498Wide d p₀ [] q).p (prime1498Wide d p₀ [] r).p
      A B e f i repr ready ht lab hd centered (a i) g u _ (fun _ => ⟨by dsimp [u]; positivity,hG⟩)
  · exact split1539 d p₀ q A sys pr (Equiv.refl _) _
  · exact split1539 d p₀ r B sys pr (finCongr h.symm) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1539
#print axioms Erdos366.Skeleton.Neutral.firstBills1539
