import SK1515Arrays
import SK1512Shift
import SK1509End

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 3900000
set_option maxRecDepth 13500


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  (p₀ : ℕ → ℕ) (cap W : ℝ)
  (start : Fin (G+1) → Cell1504 G δ tag I tree)
  (current : ↥d.positiveMass → Labels E L)

variable {k e : ℕ} (B : Board L E G k e) (sym : Alphabet d → Fin (k+1))
   (t : Fin (lengthOf B) → ℝ) (θ : ℝ) (pr : Finset Nat.Primes)
   {C V : ℝ} {D m u power : ℕ}

abbrev books1515 :=
  ∀ r j, Fin ((rawSchedule1515 d p₀ cap W start current r j).p.A) → Labels E L

def recorded1515 (old : books1515 d p₀ cap W start current) : Schedule1497 d p₀ cap G W :=
  fun r j => coveredAt1512 d B t p₀ r j (rawSchedule1515 d p₀ cap W start current r j)
     current θ (old r j)

def live1515 (F : Update G δ Unit tag I tree) (M : Factors B)
    (old : books1515 d p₀ cap W start current) : Schedule1497 d p₀ cap G W :=
  let U := recorded1515 d p₀ cap W start current B t θ old
  let init := fun w => toFrame1505 (start (reserveIndex1513 d w))
  primed1507 d p₀ U (arr1509 d B sym F M init p₀ U)

theorem apply1515 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z)
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (P₀ : Supply B) (H : Conditions B t C V m tag tree (share d))
    {x₁ : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (pl : Erdos366.GroupOrder.Placed G B.J B.P B.R e x₁ t)
    (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (Real.log G)^8)
    (init : ∀ w, Sized V (toFrame1505 (start (reserveIndex1513 d w))))
    (lim : heightAt V (G * stride B) ≤ C*(G:ℝ)^u) (steps : stride B ≤ G^power)
    (off : ∀ c, P₀.p c ∉ support1501 pr ∧ ∀ b, P₀.q c b ∉ support1501 pr)
    (nd : distinct1511 B) (h : translated1512 d B sym current θ) :
    ∃ (M : Factors B) (F : Update G δ Unit tag I tree)
      (old : books1515 d p₀ cap W start current),
      Rates B P₀ t M ∧ (∀ b p, Added b p (F b p)) ∧
      represented1509 d B sym t p₀ (recorded1515 d p₀ cap W start current B t θ old) ∧
      stepBills1497 d sys p₀ pr cap Z C D m u power
        (live1515 d p₀ cap W start current B sym t θ F M old) := by
  obtain ⟨M,F,hM,valid⟩ := Erdos366.Paths.instruments (K := Unit) (δ := δ) B Z
    P₀ pl H.logs big ht lab
  obtain ⟨old,hcur⟩ := markersAt1512 d B sym t p₀ current θ
    (rawSchedule1515 d p₀ cap W start current) H.one H.cap nd pl.2.1.2.1 h
  let U := recorded1515 d p₀ cap W start current B t θ old
  refine ⟨M,F,old,hM,valid,hcur,?_⟩
  exact installation1509 d B sym F M (fun w => toFrame1505 (start (reserveIndex1513 d w)))
    t p₀ U P₀ pr repr ready ht lab hd centered hp hG valid H hM init lim steps off hcur

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.books1515
#print axioms Erdos366.Skeleton.Neutral.recorded1515
#print axioms Erdos366.Skeleton.Neutral.live1515
#print axioms Erdos366.Skeleton.Neutral.apply1515
