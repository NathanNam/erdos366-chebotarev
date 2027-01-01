import SK1573End
import SK1574End
import SK1578End
import SK1585End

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns
open OAI.NumberTheory.Beal.Profile WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Module Finset

theorem actualPrice1587 (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop,
    ∀ (r : Run1530 d sys p₀ pr cap Z₀ C shape current G)
      (t : List (Move1493Wide d G cap)) (i : Move1493Wide d G cap),
    ∀ (ht : t.length+1 = G) {v : FinPlace E}, v.resPrime.val = r.p →
    ∀ {κ : ℝ} (Z : ScaledModel v κ) (hκ : 0 < κ),
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t i.j
    sharpRun1552 d sys p₀ pr cap Z₀ C shape current K r →
    ∀ l : ℕ, l ≤ G^40 → ∀ z : Fin q.p.A × Fin (Count d), ∀ b : Fin (batch G),
    ∀ (V : Read Z.series (fun _ => (XZ d q.p).env)) {a u : ℝ},
    0 ≤ a → a ≤ u → u ≤ (G:ℝ)^250 → (prefixes (XZ d q.p) pr l).read Z ≤ V →
    (∀ y, rank1543 d p₀ t q y < rank1543 d p₀ t q z →
      Read.tap (up u) (fun _ => observed1554 d p₀ t q i y b) ≤ V) →
    Read.tap (up a) (fun _ => observed1554 d p₀ t q i z b) ≤ V →
    ∀ {N m s : ℕ}, 1 ≤ N → max 1 (Fintype.card L)+N-1 ≤ m → m < s →
    let T := position1580 (by omega : 0 < G)
    let J := picks1509Wide d t i.j ∘ T
    let A := tests1569 d (matrix1557 d t i) (row1557 d p₀ t q z) (extraAut1577 r.B)
    let D := physical1579 d r.B r.t T J hc r.caps hκ
    let o := height1569 (H:=extra1577 r.B) d (matrix1557 d t i) (row1557 d p₀ t q z)
    (∀ g, ∀ y ∈ A g, (D y).hi * u ≤ Erdos366.Rho.top v.resPrime N m s) →
    (∀ g, ∀ y ∈ A g, ∀ x : Fin q.p.A × Alphabet d,
      (match y with
      | .inl b => active185 d g (middle1567 d b.2) (o g y) (col1557 d p₀ t q x b.1)
      | .inr _ => True) →
      jet1559 (XZ d q.p) Z g (o g y) m s (D y) u ((XZ d q.p).value x.1 b x.2) ≤ V) →
    (V ⊔ Read.tap (up u) (fun _ => observed1554 d p₀ t q i z b)).cost - V.cost ≤
      Asymptotic.const Z.U (q.p.out.mass * ((u-a) *
        ((asFactors1497Wide d p₀ pr t q).width l z.1 + selectedWidth187 d p₀ G i.M z.2 +
          (finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)))) := by
  filter_upwards [prices1578 d sys p₀ pr cap Z₀ C shape current seq K cur,
    readable1574 d p₀, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*span1518 d))]
    with G price read hw r t i ht v hv κ Z hκ q sharp l hl z b V a u ha hu htall hp hj h₀
      N m s hn hm hs T J A D o top letters
  have hlen : t.length = G-1 := by omega
  obtain ⟨_,hf,dep⟩ := price r sharp t hlen i.j
  obtain ⟨hD,hZ⟩ := dep i l hl z
  have hgrid := grid1585 d sys p₀ pr cap Z₀ C shape current r t i.j
  obtain ⟨hF,sep,simpB⟩ := panel1585 d sys p₀ pr cap Z₀ C shape current r t i.j
    ht hκ hc ht hw (matrix1557 d t i) (row1557 d p₀ t q z)
  obtain ⟨_,eq,sp,lo,_,_,unit⟩ := prime1585 d sys p₀ pr cap Z₀ C shape current r
  rw [eq,← hv] at sp lo unit
  rw [← hv] at hZ simpB
  rw [← mul_assoc]
  refine account1573 d p₀ t q i z
    (baseWidth1514 d pr p₀ G + fillers1575 r.B / (finrank ℚ E:ℝ)) ((G:ℝ)^(1/8:ℝ)) pr l
    _ (pos1579 d r.B r.t T J hκ) (extraAut1577 r.B) (auxiliary1579 r.B r.t hc r.caps hκ)
    hlen hF hgrid Z b V ha hu htall (hf b) hD hZ hp hj h₀ sp hκ hn hm hs (unit l) sep simpB top ?_
  intro g
  refine read Z lo t q i z b hlen hgrid g _ (pos1579 d r.B r.t T J hκ) u N m s
    (extraAut1577 r.B) (auxiliary1579 r.B r.t hc r.caps hκ) hκ hn hm hs (ha.trans hu)
    (top g) V hj ?_
  intro y hy x hx
  exact letters g y hy x (by cases y <;> exact hx)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actualPrice1587
