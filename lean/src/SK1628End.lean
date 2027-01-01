import SK1541End
import SK1547End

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


section
open Module Erdos366.MomentProof Erdos366.BatchGate

variable (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)

omit [IsGalois ℚ E] in
theorem prefixDvd1628 :
    ∀ᶠ G : ℕ in atTop, ∀ l ≤ 2 * G^40, ∀ i : ℕ,
      modulus pr l ∣ sourceH (primes1514 pr) (p₀ G) (denom1514 d)
        (Erdos366.WidthRange.x (denom1514 d) (p₀ G) G)
        (Erdos366.WidthRange.y (denom1514 d) G) i := by
  have hd := denomPos1514 d
  have hsame : (∏ q ∈ primes1514 pr, q) = ∏ q ∈ pr, q.val := by
    unfold primes1514
    rw [Finset.prod_image (by intro a _ b _ eq; exact Subtype.ext eq)]
  filter_upwards [eventually_ge_atTop (2 * denom1514 d)] with G hG
  have hg : 0 < G := (Nat.mul_pos (by decide) hd).trans_le hG
  have hy : 2 * G^40 ≤ Erdos366.WidthRange.y (denom1514 d) G := by
    have hpow : 2 * G^40 * denom1514 d ≤ G^99 := by
      calc
        _ = G^40 * (2 * denom1514 d) := by ring
        _ ≤ G^40 * G := Nat.mul_le_mul_left _ hG
        _ = G^41 := (pow_succ _ 40).symm
        _ ≤ _ := Nat.pow_le_pow_right hg (by decide)
    unfold Erdos366.WidthRange.y
    apply Nat.le_floor
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
    exact_mod_cast hpow
  intro l hl i
  unfold sourceH modulus
  rw [Finset.prod_pow,hsame]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ ((hl.trans hy).trans
    (Nat.le_mul_of_pos_right _ hd))) _

end

open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 7200000
set_option maxRecDepth 13500


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

open Erdos366.RingGate Erdos366.MomentProof Erdos366.ShadowAngles
open Erdos366.Skeleton.Prime

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
open Erdos366.AgreeGate
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000

omit [IsGalois ℚ E] in
theorem rawNet1628 (hp : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let q := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
      ∀ (a : Fin q.p.A) (c : Alphabet d) (l : ℕ), l ≤ 2 * G^40 → ∀ z : ℝ, z ≤ (G:ℝ)^250 →
        z * chargeWidth228 d q.p pr l (reserveDepth d p₀ G) a c -
          ((G:ℝ)^(-1:ℝ) + (G:ℝ)^(-2:ℝ)/4) ≤ pieceNet228 d q.p sys pr l z a c := by
  filter_upwards [rawSaturation1536 d sys p₀ pr cap Z C shape current hp,
    transferBounds1534 d pr p₀ hp,prefixDvd1628 d pr p₀,
    eventually_gt_atTop 0] with G raw transfer dvd hg r j
  intro q a c l hl z hz
  let j₀ : Fin G := ⟨0,hg⟩
  let i := reserveIndex1513 d (put1509 j₀.val (q.word a) c)
  let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
  let d₀ := denom1514 d
  let H := sourceH (primes1514 pr) (p₀ G) d₀ (Erdos366.WidthRange.x d₀ (p₀ G) G)
    (Erdos366.WidthRange.y d₀ G) i.val
  let A := Erdos366.RingGate.actual s r.hb r.δ r.hδ
  let m := Erdos366.BatchGate.lengths s H (p₀ G) (batch G) (Erdos366.LeafScale.digits (finrank ℚ E) d₀ G)
  let w := q.p.width a + if c ∈ zone1497 d then -reserveDepth d p₀ G else 0
  obtain ⟨ho,ht,match₀⟩ := rawIdentity1541 d sys p₀ pr cap Z C shape current r j j₀ rfl
  obtain ⟨hn,hprev,ha⟩ := match₀ a c
  obtain ⟨_,hr,hp',split,out,over,hx,allH⟩ := transfer
  have vol := wideVolume1541 d pr p₀ hp' out split hx r.hb r.δ r.hδ [] q a j₀ c
  obtain ⟨code,inj⟩ := code1541 (E:=E) (Erdos366.AgreeGate.Batch (localData A) m)
  have hs := unmarkedTap1537 d sys (r.start i) (reduction A m) code w q.p a c ho ht ha inj
    r.ready r.dep.le r.centered hg vol (raw r [] q a j₀ c sys.v₀)
  obtain ⟨hH,cover,_⟩ := allH i.val
  let : Fact (p₀ G).Prime := ⟨hp'⟩
  obtain ⟨f,hf,hq⟩ := rawPrefix1532 s r.hb hr r.δ r.hδ hH cover over split (dvd l hl i.val)
  let read := fun x => reduction A m (vector (batch G) r.δ x)
  refine lower266 d q.p a c sys pr l read code f hf hq (reserveDepth d p₀ G) _ ?_ ?_ hz
  · exact vol.trans (congrArg ((batch G:ℝ) * finrank ℚ E * ·)
      (zone1547 d q.p a c (reserveDepth d p₀ G)))
  · change now d q.p c = ∅ at hn
    change q.p.old a = ∅ at hprev
    simpa only [paid266,pieceMarkers228,hn,hprev,capWindows,Calibration.windows,Finset.sum_empty,
      zero_add,zero_mul,add_zero] using hs

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prefixDvd1628
#print axioms Erdos366.Skeleton.Neutral.rawNet1628
