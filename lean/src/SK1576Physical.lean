import SK1576Guard
import CQ11Marker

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
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)

def physical1576 (l : L) (B : Band) : Prop :=
  (∃ J : Band, (l,g,J) ∈ now d p c ∧ B.lo = p.κ₀ * J.lo ∧ B.hi = p.κ₀ * J.hi) ∨
    (l,g,B) ∈ p.old a

omit [IsGalois ℚ E] in
theorem actualWindow1576 (l : L) (B : Band) (k : Fin (batch G))
    (hB : physical1576 d g p a c l B) {Ω : World Z.series} (y : Ω.Val (fun _ => (XZ d p).Ω))
    (hy : Ω.Sees ((XZ d p).markers.read Z) y) :
    Ω.Has (Z.win (p.tag l) .id 0 (rise 0 ((G:ℝ)^300)
      (physical (1/(2:ℝ)^d.depth l) B.lo B.hi (Real.exp (-((Real.log G)^2))))))
      (fun i u => Z.sec (branchOf (v := v) (incl v) g
        ((p.pkt a c).leaf l k (y i u (a,c)))) i) := by
  let f := fun (z : (XZ d p).Ω) => z (a,c)
  have hf : (XZ d p).env.Local (p.pkt a c).env f := fun _ _ _ he => he (a,c)
  change Ω.Sees ((∑ a, ∑ c, project d p id a c (windows d p a c ((G:ℝ)^300) p.κ₀ p.pos
      (now d p c) + windows d p a c ((G:ℝ)^300) 1 one_pos (p.old a))).read Z) y at hy
  rw [Test.read_sum] at hy
  have block := (World.sees_finset_sup.mp hy).2 a (Finset.mem_univ a)
  rw [Test.read_sum] at block
  have live := (World.sees_finset_sup.mp block).2 c (Finset.mem_univ c)
  change Ω.Sees ((Test.pull hf (windows d p a c ((G:ℝ)^300) p.κ₀ p.pos (now d p c) +
    windows d p a c ((G:ℝ)^300) 1 one_pos (p.old a))).read Z) y at live
  rw [Test.read_pull,World.sees_comap (A := fun _ => (XZ d p).env)
    (B := fun _ => (p.pkt a c).env) (f := fun _ => f) (.of_forall fun _ => hf),
    Test.read_add,World.sees_sup] at live
  suffices ∃ (scale : ℝ) (hs : 0 < scale) (J : Band) (U : Labels E L),
      (l,g,J) ∈ U ∧ B.lo = scale * J.lo ∧ B.hi = scale * J.hi ∧
      Ω.Sees ((windows d p a c ((G:ℝ)^300) scale hs U).read Z)
        (fun i u => f (y i u)) by
    obtain ⟨scale,hs,J,U,mem,lo,hi,w⟩ := this
    rw [windows,Test.read_sum] at w
    have window := (World.sees_finset_sup.mp w).2 (l,g,J) mem
    rw [Test.read_sum] at window
    have one := (World.sees_finset_sup.mp window).2 k (Finset.mem_univ k)
    let q := RingOfIntegers.mapRingHom g.toRingHom
    let mk := Win.marker (A := (p.pkt a c).env) (p.tag l)
      (fun z => q ((p.pkt a c).leaf l k z)) (fun _ _ he => congrArg q ((p.pkt a c).ht l k he))
    change Ω.Sees ((Test.win mk (expanded d l J scale hs G) ((G:ℝ)^300)).read Z)
      (fun i u => f (y i u)) at one
    rw [Test.read_win, Win.slope_one (w:=mk) rfl, Win.sees_read] at one
    have hx := one.2.has
    change Ω.Has (Z.view (.full (p.tag l)) .id 0 ((expanded d l J scale hs G).lid 0 ((G:ℝ)^300) 0))
      (fun i u => Z.glob i (q ((p.pkt a c).leaf l k (f (y i u))))) at hx
    rw [Erdos366.BillIdentity.closed_band] at hx
    have same : physical (1/(2:ℝ)^d.depth l) B.lo B.hi (Real.exp (-((Real.log G)^2))) =
        Icc (expanded d l J scale hs G).lo (expanded d l J scale hs G).hi := by
      simp only [physical,lo,hi,expanded,share,one_div,mul_assoc]
    rw [same]
    exact hx.congr (.of_forall fun i => funext fun _ =>
      (Erdos366.SplitDigits.actual Z g _ i).symm)
  rcases hB with ⟨J,mem,lo,hi⟩|mem
  · exact ⟨p.κ₀,p.pos,J,now d p c,mem,lo,hi,live.2.1⟩
  · exact ⟨1,one_pos,B,p.old a,mem,(one_mul _).symm,(one_mul _).symm,live.2.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.physical1576
#print axioms Erdos366.Skeleton.Neutral.actualWindow1576
