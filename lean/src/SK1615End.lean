import SK1615Cost
import SK1610End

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


open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
open Global366.GainLink Global366.RealLocal
open Real
open scoped NumberField BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 18500

open Global366.GainLink.Packet
local notation "Y₀" => Extra (Padded d)

theorem bothMean1615 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (cap : ℝ) (hc : 0 < cap)
    (f : ∀ G : ℕ, Fin (G^2) → Plan (blank1593 d Y₀) G)
    (hu : candidateUpper1529 (blank1593 d Y₀) sys p₀ pr cap
      (fun G j => XZ (blank1593 d Y₀) (f G j)))
    (hf : candidateUpper d sys p₀ pr cap (fun G j => XZ d (retain1595 d Y₀ (f G j))))
    (hp : Tendsto (fun G : ℕ => log (p₀ G) / (log G)^3) atTop (𝓝 1)) :
    let N := Fintype.card (Letters (Padded d) (Coord n S))
    ∃ (bound : ℝ) (err : ℕ → ℝ), 0 < bound ∧ Tendsto err atTop (𝓝 0) ∧
    let C := max 5 bound
    ∀ (H : ℝ) (h : Fin N → ℝ), StrictAnti h → (∀ i, 0 < h i ∧ h i < H) →
    0 < H → H ≤ cap → ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ j : Fin (G^2),
      ∀ M : Matrix (Fin N) (Letters (Padded d) (Coord n S)) (𝓞 E),
      Function.Bijective M.mulVec → boundedEntries M (exp ((G:ℝ)^2)) →
      ∀ q : Fin N → ℕ, admissiblePrimes E G q →
      ∃ R U T, retained1594 G (scaledMass d) (reserveDepth d p₀ G) bound (err G) M q R U T ∧
        boundedEntries R (exp (C * (G:ℝ)^3)) ∧ boundedEntries U C ∧
        (let e := index1604 d
        let u := restrictTo (blank1593 d Y₀) (f G j) (spare1595 d Y₀)
        (prefixMean G fun l => front1613 d Y₀ sys pr (f G j) l M H h +
          increment u sys pr l (T.submatrix e.symm id) (levels1606 d e H h) -
          H * shiftSlope187 u pr l (Fintype.card (Current d)) (reserveDepth d p₀ G)) ≤
          delta1614 d M q H h + ε) ∧
        ∀ p : ℕ, p.Prime → Split E p → (G:ℝ)^6/2 ≤ Real.log p →
        ∀ (g : Gal(E/ℚ)) m, m < d.mesh.N →
        ∀ u ∈ Set.Ioo (d.mesh.z m) (d.mesh.z (m+1)),
        ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card L → oneLayer d p M R U g u a H h := by
  intro N
  obtain ⟨B,δ,hB,hδ,basis⟩ := reverseMean1610 d sys p₀ pr cap hc f hu hp
  refine ⟨B,δ,hB,hδ,?_⟩
  intro C H h ha hh hH hcap ε hε
  have he : 0 < ε/3 := by positivity
  filter_upwards [basis H h ha hh hH hcap (ε/3) he,
    blankMean1613 d Y₀ sys pr p₀ cap f hc hu (ε/3) he,
    hf (ε/3) he, eventually_gt_atTop 0] with G good blank fwd hg
  intro j M hm hb q hq
  obtain ⟨R,U,T,cert,hr,hU,rev,one⟩ := good j M hm hb q hq
  refine ⟨R,U,T,cert,hr,hU,?_,one⟩
  intro e u
  have blank' := blank j H hH.le hcap
  have est := costs1615 d sys p₀ pr (f G j) M hm q H h hH.le (fun i => (hh i).1.le)
    (fun l => increment u sys pr l (T.submatrix e.symm id) (levels1606 d e H h))
    (a:=ε/3) (b:=ε/3) (c:=ε/3)
    hg (by rw [← identEq1615 E Y₀]; exact blank')
    (fwd j M hm hb h ha.antitone (fun i => ⟨(hh i).1.le,(hh i).2.le.trans hcap⟩)) rev
  exact est.trans_eq (congrArg (fun b => delta1614 d M q H h + b)
    (show ε/3 + ε/3 + ε/3 = ε by ring))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bothMean1615
