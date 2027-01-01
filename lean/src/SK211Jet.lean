import SK211JBase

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



open OAI.NumberTheory.Beal.Profile
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (v : FinPlace E) (Z : ScaledModel v a.κ₀)
  (W : World Z.series) (u : W.Val (fun _ => (first d a).Ω))

/-- The primed clause on an actual maximal run, at the scaled height. -/
theorem runJet211 (z : ℝ) (hc : markerClause d a) (hz : 0 < z)
    (hx : W.Sees (((plain d b t U a l).scale z).read Z) u)
    (α : Fin a.A) (k : Fin (batch G)) (r : LiveRun d) (N prec root : ℕ)
    (hN : 1 ≤ N) (hp : Fintype.card L + N - 1 ≤ prec) (hr : prec < root)
    (ht : d.mesh.z d.mesh.N * (z * (G:ℝ)^300 / jetLoss d) ≤
      Erdos366.Rho.top v.resPrime N prec root) :
    W.Has (Erdos366.Rho.arithmetic Z a.out (Erdos366.SplitDigits.incl v)
      r.val.1 0 (runOrder d r) prec root (rise 0 (z * (G:ℝ)^300 / jetLoss d) (runBand d r)))
      (fun j ω => modO (v.resPrime.val^prec)
        (primedValue d k (first d a) α (jetKey d r) (u j ω))) := by
  have hj := hc v a.κ₀ a.pos Z z (z*(G:ℝ)^300) hz (by positivity) le_rfl
    r.val.1 _ _ r.property.1 r.val.2.2.2 r.property.2 N prec root hN hp hr
  dsimp only at hj
  rw [div_self a.pos.ne',one_mul,one_mul] at hj
  have hb : d.mesh.z r.val.2.2.1 * (z * (G:ℝ)^300 / jetLoss d) ≤
      Erdos366.Rho.top v.resPrime N prec root :=
    (mul_le_mul_of_nonneg_right (runRight d r) (by unfold jetLoss; positivity)).trans ht
  have hs : W.Sees (jetReading d (first d a) Z r.val.1 (runOrder d r) prec root
      (runBand d r) (z * (G:ℝ)^300 / jetLoss d) (primedValue d k (first d a) α (jetKey d r))) u := by
    rw [← primed211]
    exact hx.mono ((hj hb α k).2.trans (scaledBase211 d b t U a l v Z z))
  exact ((World.sees_read (P := Erdos366.Rho.arithmetic Z a.out (Erdos366.SplitDigits.incl v)
    r.val.1 0 (runOrder d r) prec root (rise 0 (z * (G:ℝ)^300 / jetLoss d) (runBand d r)))
    (.of_forall fun _ => (componentTyped (first d a) α k (jetKey d r)).post
      (modO (v.resPrime.val^prec)))).mp hs).2

/-- Supply on one original mesh cell for any requested live order.
All packet indices and the selected precision, root and scale are retained. -/
theorem jet211 (z H : ℝ) (hc : markerClause d a) (hz : 0 < z)
    (hH : 0 ≤ H) (hle : H ≤ z * (G:ℝ)^300 / jetLoss d)
    (hx : W.Sees (((plain d b t U a l).scale z).read Z) u)
    (α : Fin a.A) (k : Fin (batch G)) (i : ↥d.positiveMass) (g : Gal(E/ℚ))
    (m q N prec root : ℕ) (hm : m < d.mesh.N) (hq : 0 < q)
    (hcount : q ≤ counts d.marked i.val g (d.mesh.z m)) (hN : 1 ≤ N)
    (hp : Fintype.card L + N - 1 ≤ prec) (hr : prec < root)
    (ht : d.mesh.z d.mesh.N * (z * (G:ℝ)^300 / jetLoss d) ≤
      Erdos366.Rho.top v.resPrime N prec root) :
    W.Has (Erdos366.Rho.arithmetic Z a.out (Erdos366.SplitDigits.incl v) g 0 q prec root
      (rise 0 H (Set.Ico (d.mesh.z m) (d.mesh.z (m+1)))))
      (fun j ω => modO (v.resPrime.val^prec)
        (primedValue d k (first d a) α (.inl (.inl i)) (u j ω))) := by
  let j : PriorTile d i := ⟨(g,⟨m,hm⟩),hq.trans_le hcount⟩
  obtain ⟨r,hi,hg,ho,hs⟩ := tileRun d i v.resPrime j
  change r.val.1 = g at hg
  have hq' : q ≤ runOrder d r := hcount.trans ho.ge
  have hu := runJet211 d b t U a l v Z W u z hc hz hx α k r N prec root hN hp hr ht
  have hw := hu.mono (restrictJet211 d a v Z r ((tileBands d i v.resPrime).band j)
    hs hH hle hq' hN hp hr ht)
  unfold jetKey at hw
  rw [hi,hg] at hw
  exact hw


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.runJet211
#print axioms Erdos366.Skeleton.Neutral.jet211
