import SK1588Height
import SK1576End
import SK1582End
import SK1587End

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
open Erdos366.RawPacket

theorem coordinate1588 (seq : splitSequence E pr p₀) (K : ℝ) (hc : 1 ≤ C)
    (cur : ∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) :
    ∀ᶠ G : ℕ in atTop,
    ∀ (r : Run1530 d sys p₀ pr cap Z₀ C shape current G)
      (t : List (Move1493Wide d G cap)) (i : Move1493Wide d G cap),
    t.length+1 = G → ∀ {v : FinPlace E}, v.resPrime.val = r.p →
    ∀ {κ : ℝ} (Z : ScaledModel v κ), 0 < κ →
    let q := schedule1530 d sys p₀ pr cap Z₀ C shape current r t i.j
    let body := liveCell1552 d sys p₀ pr cap Z₀ C shape current r t i.j
    sharpRun1552 d sys p₀ pr cap Z₀ C shape current K r →
    ∃ P : (Fin q.p.A × Alphabet d) → Read Z.series (fun _ => (XZ d q.p).env),
    (∀ x, (P x).Realizes (fun k =>
      ((body x.1 x.2).body (Z.series.lab k)).comap (fun y => y x))) ∧
    ∀ l : ℕ, l ≤ G^40 → ∀ z : Fin q.p.A × Fin (Count d), ∀ b : Fin (batch G),
    ∀ (V : Read Z.series (fun _ => (XZ d q.p).env)) {a u : ℝ},
    0 ≤ a → a ≤ u → u ≤ (G:ℝ)^250 → (∀ x, P x ≤ V) →
    (XZ d q.p).markers.read Z ≤ V → (prefixes (XZ d q.p) pr l).read Z ≤ V →
    (∀ y, rank1543 d p₀ t q y < rank1543 d p₀ t q z →
      Read.tap (up u) (fun _ => observed1554 d p₀ t q i y b) ≤ V) →
    Read.tap (up a) (fun _ => observed1554 d p₀ t q i z b) ≤ V →
    (V ⊔ Read.tap (up u) (fun _ => observed1554 d p₀ t q i z b)).cost - V.cost ≤
      Asymptotic.const Z.U (q.p.out.mass * ((u-a) *
        ((asFactors1497Wide d p₀ pr t q).width l z.1 + selectedWidth187 d p₀ G i.M z.2 +
          (finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)))) := by
  filter_upwards [actualPrice1587 d sys p₀ pr cap Z₀ C shape current seq K hc cur,
      height1588 (depth shape)] with G cost size r t i ht v hv κ Z hκ q body sharp
  obtain ⟨hg,hd,hD⟩ := size
  obtain ⟨P,hP,hmarks⟩ :=
    supply1576 d sys p₀ pr cap Z₀ C shape current r t i.j Z hg hd hκ
  refine ⟨P,hP,?_⟩
  intro l hl z b V a u ha hu top hV markers hpref earlier old
  let T := position1580 hg
  let J := picks1509Wide d t i.j ∘ T
  let M := matrix1557 d t i
  let y := row1557 d p₀ t q z
  let A := tests1569 d M y (extraAut1577 r.B)
  let D := physical1579 d r.B r.t T J hc r.caps hκ
  let o := height1569 (H:=extra1577 r.B) d M y
  let I := Σ g : Gal(E/ℚ), ↥(A g)
  let active := fun j : I => fun x : Fin q.p.A × Alphabet d =>
    match j.2.val with
    | .inl c => active185 d j.1 (middle1567 d c.2) (o j.1 j.2.val) (col1557 d p₀ t q x c.1)
    | .inr _ => True
  have hh : u ≤ (G:ℝ)^300 / 3^depth r.tree := by rw [r.dep]; exact top.trans hD
  have cov := covers1582 d sys p₀ pr cap Z₀ C shape current r t i.j ht hκ hc cur M y
  obtain ⟨N,hn,req⟩ := (hmarks (fun j : I => j.1) (fun j => D j.2.val)
    (fun j => o j.1 j.2.val) active u (ha.trans hu) hh
    (fun j x hx => cov j.1 j.2.val j.2.property x (by
      rcases j with ⟨g,⟨c,hc'⟩⟩
      cases c <;> exact hx))).exists
  obtain ⟨m,s,hm,hs,hdigit⟩ := depth1588 v.resPrime N (max 1 (Fintype.card L)) hn
  obtain ⟨energy,pass⟩ := req m s hm hs hdigit
  refine cost r t i ht hv Z hκ sharp l hl z b V ha hu top hpref earlier old hn hm hs ?_ ?_
  · exact fun g j hj => energy ⟨g,j,hj⟩
  · exact fun g j hj x hx => pass V hV markers ⟨g,j,hj⟩ x (by cases j <;> exact hx) b

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coordinate1588
