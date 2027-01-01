import SK1864End
import SK1748Step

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
attribute [local instance] additive1501 scalar1501
open Global366.GainLink.Packet

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
  (x₀ : Move1493Wide d G cap)
  (q : Array1497Wide d p₀ t W) (r : Array1497Wide d p₀ (x₀::t) W)
  (A : Fin q.p.A → Alphabet d → Cell1504 G δ tag I tree)
  (B : Fin r.p.A → Alphabet d → Cell1504 G δ tag I tree)

variable (pr : Finset Nat.Primes) (C : ℝ) (m s k : ℕ)
set_option maxHeartbeats 1150000
omit [IsGalois ℚ E]
open Real

theorem endpoint1865 {z : ℝ} (hz : 2 ≤ z) : 5 * z^(-(2:ℝ)) ≤ 9 / (2*z) := by
  have zp : 0 < z := by linarith
  rw [Real.rpow_neg zp.le, Real.rpow_two]
  field_simp
  linarith

theorem exchange1865 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) {D : ℕ}
    (ready : accurate1840 Z C D m s k G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (hx : (x₀::t).length < G)
    (a : aligned1864 d p₀ t x₀ q r A B pr C m s k hx) :
    ∀ l : ℕ, price1493 d sys pr (asFactors1497Wide d p₀ pr t (active1507Wide d p₀ t q A))
        x₀.M x₀.h l ≤
      price1493 d sys pr (asFactors1497Wide d p₀ pr (x₀::t) (active1507Wide d p₀ (x₀::t) r B))
        (reserveRows187 d) 0 l + (Count d:ℝ) * (9 / (2 * (G:ℝ))) := by
  let Q := assigned1507Wide d p₀ t q A
  let R := assigned1507Wide d p₀ (x₀::t) r B
  let j := vacant1498Wide d t x₀ hx
  let g := within1498 j (grid1498Wide d t) (reorder1498 d x₀.M)
  obtain ⟨e,f,he,hf,hh,ha,hb⟩ := matched1507Wide d p₀ t x₀ Q R hx
  let u := fun z => depth1498Wide d p₀ t Q x₀.h (e.symm z)
  have ub : u = atDepth1499 d (prime1498Wide d p₀ (x₀::t) R).p f 0 := funext hh
  intro l
  let c₁ := tensorBill1500Wide d p₀ t Q sys pr e g u l
  let c₂ := tensorBill1500Wide d p₀ (x₀::t) R sys pr f g u l
  have hg' : 2 ≤ (G:ℝ) := by exact_mod_cast (show 2 ≤ G by simp only [List.length_cons] at hx; omega)
  have cmp (i : Alphabet d) : c₁ i ≤ c₂ i + (9 / (2 * (G:ℝ))) := by
    refine le_trans ?_ (add_le_add_right (endpoint1865 hg') _)
    let : Nonempty (Part1498 (Alphabet d) j) := ⟨(fun _ => i,i)⟩
    exact readWalk1841 d pr C m s k (prime1498Wide d p₀ t q).p (prime1498Wide d p₀ (x₀::t) r).p
      A B e f i repr ready ht lab hd centered (a e f he hf i) g u l (fun b =>
        bounded1507Wide d p₀ t x₀ Q hp (by omega) hG (e.symm (i,b)))
  have ha' := decompose1500 d (prime1498Wide d p₀ t Q).p e g x₀.M x₀.h sys pr l ha
  have hb' := decompose1500 d (prime1498Wide d p₀ (x₀::t) R).p f g (reserveRows187 d) 0 sys pr l hb
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cmp i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  refine ha'.le.trans ?_
  refine le_trans ?_ (add_le_add_left hb'.symm.le _)
  unfold c₂ at sum
  rw [ub] at sum
  exact (sub_le_sub sum le_rfl).trans_eq (by rw [add_sub_right_comm]; rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.endpoint1865
#print axioms Erdos366.Skeleton.Neutral.exchange1865
