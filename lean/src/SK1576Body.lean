import SK1576Guard
import CG77Through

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
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (g : Gal(E/ℚ))
open Erdos366.TapPrice Erdos366.BaseChange Erdos366.RawPacket Erdos366.RemovalGate Erdos366.SourceCost
open Erdos366.PacketFamily Erdos366.ShadowField Erdos366.MarkerFee
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)

omit [IsGalois ℚ E] in
theorem body1576 {D : Z.ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (Γ : Ctx Z.series D) (y : ∀ i, D i → b.Y)
    (hy : (Erdos366.TwoCuts.actual Z b.B b.body).Ext Γ y)
    (ord : Ordered I t) (lab : labels tag t) :
    let Ω := canonical Γ
    let z : Ω.Val (fun _ => Extension (batch G) δ) := fun i u => b.out (sample Γ y i u)
    let X := fun l i u => b.leaf.f (b.back (sample Γ y i u)) l
    Ω.Typed (rootSector t) z ∧ Erdos366.ImageGate.Through Ω I t
      (fun l => letter δ (b.leaf.M l) Ω (X l)) z ((G:ℝ)^300) := by
  intro Ω z X
  let F := Erdos366.ShadowProduct.table (batch_positive G) δ (frame E)
  have ha : Γ.Assigns (fun _ => b.B) y :=
    ((Ctx.assigns_base Z.series (fun _ => b.B)).ext (Ctx.more_ext _ _)).ext hy
  obtain ⟨_,_,r⟩ := keep_shadow (((side_of_formed b.valid).2.2 Z).2 ()) hy
  let a := fun l => F ∘ leaf_map b.leaf l ∘ b.back
  have ae (l : L) (x : b.Y) :
      a l x = vector (batch G) δ ((b.leaf.M l).mulVec (b.leaf.f (b.back x) l).val) :=
    Erdos366.ImageGate.matrix_read (δ := δ) (M := b.leaf.M)
      (batch_positive G) (b.leaf.f (b.back x)) l
  have ty (l : L) : b.B.Typed (tag l) (a l) := by
    intro x x' h
    have eq : (b.leaf.f (b.back x) l).val = (b.leaf.f (b.back x') l).val :=
      funext fun k => (piece1505 b).ht l k h
    rw [ae,ae,eq]
  have leafEq : (fun l => letter δ (b.leaf.M l) Ω (X l)) =
      fun l => port Γ (fun i => a l ∘ y i) := by
    funext l i u
    exact (ae l (sample Γ y i u)).symm
  refine ⟨Internal.World.generic_typed r.1,?_⟩
  rw [leafEq]
  refine Erdos366.PortGate.realized_through (Z.tendsto_b.comp Z.tendsto_fst) ord
    (by change (0:ℝ) ≤ (G:ℝ)^300; positivity) ?_ r
  intro R fin rng φ
  refine pass_leaves ?_ lab
  intro J i hi
  change J = tag i at hi
  subst J
  exact ⟨(ha.typed (.of_forall fun _ => ty i)).mono fun j h => h.post (φ j),
    ha.2.map (fun j => φ j ∘ a i)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.body1576
