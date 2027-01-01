import SK1692Physical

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


open Global366.GainLink.Packet
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.DriftGate Erdos366.QuotientTerm Erdos366.CoordinateGate Erdos366.MarkerGate
open Erdos366.RingGate Erdos366.Product
open MeasureTheory Set
open scoped NumberField BigOperators
set_option maxHeartbeats 475000
set_option maxRecDepth 18000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (g : Gal(E/ℚ))
open Erdos366.Action WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass)

omit [IsGalois ℚ E] in
theorem own1790 (T : ℝ) (l : L) (B : Band) (k : Fin (batch G))
    (hB : ∃ J : Band, (l,g,J) ∈ p.current i ∧ B.lo = p.κ₀ * J.lo ∧ B.hi = p.κ₀ * J.hi)
    {Ω : World Z.series} (y : Ω.Val (fun _ => (first d p).Ω))
    (hy : Ω.Sees ((own d p a i T).read Z) y) :
    let c : Padded d ⊕ Coord n S := Sum.inl (Sum.inl i)
    Ω.Has (Z.win (p.tag l) .id 0 (rise 0 T
      (physical (1/(2:ℝ)^d.depth l) B.lo B.hi (Real.exp (-((Real.log G)^2))))))
      (fun j u => Z.sec (branchOf (v := v) (incl v) g
        ((p.pkt a (onX d c)).leaf l k (y j u (a,c)))) j) := by
  intro c
  let ι := onX d
  let f := fun (z : (restrictTo d p ι).Ω) => z (a,c)
  have hf : (restrictTo d p ι).env.Local (p.pkt a (ι c)).env f := fun _ _ _ he => he (a,c)
  change Ω.Sees ((Test.pull hf (windows d p a (ι c) T p.κ₀ p.pos (p.current i))).read Z) y at hy
  rw [Test.read_pull,World.sees_comap (A := fun _ => (restrictTo d p ι).env)
    (B := fun _ => (p.pkt a (ι c)).env) (f := fun _ => f) (.of_forall fun _ => hf)] at hy
  suffices ∃ (scale : ℝ) (hs : 0 < scale) (J : Band) (U : Labels E L),
      (l,g,J) ∈ U ∧ B.lo = scale * J.lo ∧ B.hi = scale * J.hi ∧
      Ω.Sees ((windows d p a (ι c) T scale hs U).read Z)
        (fun i u => f (y i u)) by
    obtain ⟨scale,hs,J,U,mem,lo,hi,w⟩ := this
    rw [windows,Test.read_sum] at w
    have window := (World.sees_finset_sup.mp w).2 (l,g,J) mem
    rw [Test.read_sum] at window
    have one := (World.sees_finset_sup.mp window).2 k (Finset.mem_univ k)
    let q := RingOfIntegers.mapRingHom g.toRingHom
    let mk := Win.marker (A := (p.pkt a (ι c)).env) (p.tag l)
      (fun z => q ((p.pkt a (ι c)).leaf l k z)) (fun _ _ he => congrArg q ((p.pkt a (ι c)).ht l k he))
    change Ω.Sees ((Test.win mk (expanded d l J scale hs G) T).read Z)
      (fun i u => f (y i u)) at one
    rw [Test.read_win, Win.slope_one (w:=mk) rfl, Win.sees_read] at one
    have hx := one.2.has
    change Ω.Has (Z.view (.full (p.tag l)) .id 0 ((expanded d l J scale hs G).lid 0 T 0))
      (fun i u => Z.glob i (q ((p.pkt a (ι c)).leaf l k (f (y i u))))) at hx
    rw [Erdos366.BillIdentity.closed_band] at hx
    have same : physical (1/(2:ℝ)^d.depth l) B.lo B.hi (Real.exp (-((Real.log G)^2))) =
        Icc (expanded d l J scale hs G).lo (expanded d l J scale hs G).hi := by
      simp only [physical,lo,hi,expanded,share,one_div,mul_assoc]
    rw [same]
    exact hx.congr (.of_forall fun i => funext fun _ =>
      (Erdos366.SplitDigits.actual Z g _ i).symm)
  obtain ⟨J,mem,lo,hi⟩ := hB
  exact ⟨p.κ₀,p.pos,J,p.current i,mem,lo,hi,hy.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.own1790
