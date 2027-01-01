import SK1700Cap
import SK1694End
import SK1698End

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


open Erdos366.QuotientTerm Erdos366.Columns Erdos366.BatchGate WindowPrice
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Finset
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 5500000
set_option maxRecDepth 26000
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile Erdos366.RawPacket
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

theorem framePrice1700 (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) (n₀ : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z₀ C shape current G),
    sharpRun1552 d sys p₀ pr cap Z₀ C shape current K r →
    ∀ (t : List (Move1493Wide d G cap)) (j : Fin (G^2)) (ht : t.length < G)
      {v : FinPlace E}, v.resPrime.val = r.p → ∀ {κ : ℝ} (Z : ScaledModel v κ) (hκ : 0 < κ),
    ∀ {I : Type} [Fintype I] (ι : I → Alphabet d),
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t j
    let V := restrictTo d q.p ι
    let W := newer1694 d r.B r.t ⟨t.length,ht⟩ κ hκ
    let J := max 1 (Fintype.card L)
    let body := liveCell1552 d sys p₀ pr cap Z₀ C shape current r t j
    ∃ P : (Fin q.p.A × I) → Read Z.series (fun _ => V.env),
    (∀ x, (P x).Realizes (fun k =>
      ((body x.1 (ι x.2)).body (Z.series.lab k)).comap (fun y => y x))) ∧
    ∀ (a : Fin q.p.A → ℝ) (β : ℝ), 0 ≤ β → (∀ α, 0 ≤ a α ∧ a α+β ≤ (G:ℝ)^250) →
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ r' s : ℕ, J+N-1 ≤ r' → r' < s → N ≤ v.resPrime.val^(s-r') →
    (∀ c, (W c).hi * (G:ℝ)^250 ≤ Erdos366.Rho.top v.resPrime N r' s) ∧
    ∀ (p : Fin (G^2) → Fin n₀ → ℕ), (∀ i, admissiblePrimes E G (p i)) →
    let Q := aux1680 p
    ∀ (l : ℕ), l ≤ G^40 → ∀ (ρ : I ≃ Fin (Fintype.card I)) (z : Fin q.p.A × I) (b : Fin (batch G)),
    let X := signal V z.1 b (ident1615 E I z.2)
    ∀ (R : Read Z.series (fun _ => V.env)) (f : Gal(E/ℚ) → now1694 d G → Fin J → ℝ)
      (m : residueSlots1672 E Q → ℝ),
    (∀ x, P x ≤ R) → V.markers.read Z ≤ R → (prefixes V pr l).read Z ≤ R →
    (∀ y : Fin q.p.A × I, (key1656 d p₀ t q y.1,ρ y.2) < (key1656 d p₀ t q z.1,ρ z.2) →
      Read.tap (up (a z.1+β)) (fun _ => signal V y.1 b (ident1615 E I y.2)) ≤ R) →
    Read.tap (up (a z.1)) (fun _ => X) ≤ R →
    (∀ g c i, f g c i ∈ Set.Icc 0 β) → (∀ x, m x ∈ Set.Icc 0 β) →
    (∀ x, Read.tap (up (a z.1+m x)) (fun _ y => residueMap x.2.val (X y)) ≤ R) →
    (∀ g c (i : Fin J), jet1559 V Z g (i.val+1) r' s (W c) (a z.1+f g c i) X ≤ R) →
    (R ⊔ Read.tap (up (a z.1+β)) (fun _ => X)).cost - R.cost ≤
      Asymptotic.const Z.U (q.p.out.mass*(β * ((asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ)*Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)) -
        ((∑ g, ∑ c, ∑ i, (W c).len * f g c i) +
          ∑ x : residueSlots1672 E Q, m x * Real.log (Nat.card (rf186 x.2.val))))) := by
  filter_upwards [savings1696 d sys p₀ pr cap Z₀ C shape current seq K cur (max 1 (Fintype.card L)) n₀,
    issued1698 d sys p₀ pr cap Z₀ C shape current hc cur,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*span1518 d))]
    with G price issue hw r sharp t j ht v hv κ Z hκ I inst ι q V W J body
  let pos : Fin G := ⟨t.length,ht⟩
  let pick := picks1509Wide d t j
  let D := older1694 d r.B r.t pick pos hc r.caps hκ
  let M := fun i : used1689 G t.length => pastRows1682 d t i.val
  let A := filled1689 r.B (t.length+1)
  let τ := fun i : A => extraAut1577 r.B i.val
  obtain ⟨_,eq,_,_,_,hinj,_⟩ := prime1585 d sys p₀ pr cap Z₀ C shape current r
  rw [eq,← hv] at hinj
  have hp : 0 < (v.resPrime.val:ℝ) := Nat.cast_pos.mpr v.resPrime.property.pos
  obtain ⟨sep,Y⟩ := separated1694 d r.B r.t pick pos hc r.caps hκ hw hp hinj
  obtain ⟨P,realize,pass⟩ := issue r t j ht hv Z hκ ι
  refine ⟨P,realize,?_⟩
  intro a β hβ ha
  have avail := pass (fun z => a z.1 + β)
    (fun z => ⟨add_nonneg (ha z.1).1 hβ,(ha z.1).2⟩)
  filter_upwards [avail,finiteCap1700 v.resPrime W ((G:ℝ)^250)] with N ready top
  refine ⟨ready.1,?_⟩
  intro r' s hr hs hn
  refine ⟨top _ _ hn,?_⟩
  intro p pp Q l hl ρ z b X R f m hR markers prefix' earlier mid hf hm res jets
  let y := fun i : used1689 G t.length => key1656 d p₀ t q z.1 i.val
  have hb := oldBill1689 d r.B r.t hc r.caps hκ p₀ t q z.1 _
    (pos1579 d r.B r.t (left1694 pos) (pick ∘ left1694 pos) hκ)
  refine price r sharp t ht j p pp hv Z hκ l hl ι ρ b z (N:=N) (r:=r') (s:=s)
    (tests1569 d M y τ) D (height1569 (H:=A) d M y) W f m R (ha z.1).1 hβ (ha z.1).2
    prefix' earlier mid (le_max_left _ _) ready.1 hr hs (sizes1569 d M y τ) hf hm res sep Y hb ?_ ?_ jets
  · refine ready.2 r' s hr hs hn z b R hR markers ?_
    intro α hα
    exact earlier (α,z.2) ⟨⟨hα.le,le_rfl⟩,fun h => hα.not_ge h.1⟩
  · intro c
    exact (mul_le_mul_of_nonneg_left (ha z.1).2
      ((W c).pos.trans (W c).lt).le).trans (top _ _ hn c)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.framePrice1700
