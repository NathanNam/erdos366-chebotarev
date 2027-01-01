import SK182Residual
import SK182Paid
import SK182JetPull
import SK182Post
import SK178Transport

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.HeadBlock
open Erdos366.Leading OAI.NumberTheory.Beal.Jets
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
  (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
  (R : Bases (𝓞 E) B) (t : Option S → ℝ) (U : ℝ)

/-- Transport the actual integral 6.21 calculation to the three-way meet.
No commutation of pullback with intersection is assumed. -/
theorem move182 (hd : d.Regular) (hb : padded d b) (hp : p ∈ b.pr)
    (hR : (assemble B R).val = (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm)
    (hshift : ∀ j, shifted B (offset182 d t) j =
      t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j))
    (hrem : contacts182 d b p v - packetContactAt d p v ≤
      heads182 d b p v B R - graphVolume d b p v)
    (a : Calibration.Plan d G) (l k : ℕ)
    (u : ℕ) [NeZero u] [NeZero (modulus b.pr l * u)]
    (h : modulus b.pr (l+k) ∣ modulus b.pr l * u)
    (F : JetRange (G := G) d p v (modulus b.pr l * u))
    (hpaid : ∀ j, integral182 d b p v B R t U a l k j F.prec F.root)
    (hn : exponent v.val.resPrime u = F.prec) (hs : v.val.resPrime.val^k ∣ u)
    (hf : ∀ i, 0 ≤ a.floor i) (hh : ∀ i, a.floor i ≤ (G:ℝ)^250)
    (hG : (G:ℝ)^250 ≤ jetHeight d G) (Z : ScaledModel v.val a.κ₀) :
    meetLower d b t U p v a l k Z _ hp h
      (rowParts d b t U p v a Z _ (fullJets d p v a Z _ F)) := by
  let : NeZero (modulus b.pr l) := ⟨(modulusPositive _ _).ne'⟩
  let y₀ := rowParts d b t U p v a Z _ (fullJets d p v a Z _ F)
  intro j
  have hs₀ := hpaid j u hn hs Z
  unfold SourceCost at hs₀
  dsimp only at hs₀
  have hl := (BProbe.scale_le Z.U a.out).mpr
    ((le_add_of_nonneg_right (sub_nonneg.mpr hrem) :
      overlap d b t p v ≤ _).trans_eq (residual182 d b p v B R hd hb t).symm)
  refine (hl.trans_eq hs₀.symm).trans ?_
  refine move178 (up (a.floor j.1)) (perm182 d b (modulus b.pr l * u))
    (permOnto182 d b _) _ _ _ _ _ _ _ _ (Probe.tap_le_pull _ _ _)
    (pre182 d b U p v a l k Z u hp h y₀ j) ?_ ?_
    (post182 d b U p v a l k Z u hp h hs y₀ j).le
  · exact jetPull182 d b p v a Z _ F j Finset.univ.toList (hf _) (hh _) hG
  · exact flagPull182 d b _ p v t U a Z j B R hR hshift

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.move182
