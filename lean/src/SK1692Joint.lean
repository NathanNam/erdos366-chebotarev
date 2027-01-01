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
set_option maxHeartbeats 580000
set_option maxRecDepth 18000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (g : Gal(E/ℚ))
open Erdos366.BaseChange Erdos366.RawPacket Erdos366.RemovalGate Erdos366.SourceCost
open Erdos366.PacketFamily Erdos366.ShadowField Erdos366.MarkerFee
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)
open WindowPrice
variable (p : Plan d G) {C₀ : Type} [Fintype C₀] (ι : C₀ → Alphabet d) (a : Fin p.A) (c : C₀)

theorem joint1692 (f : (restrictTo d p ι).Ω → b.Y) (hf : (restrictTo d p ι).env.Local b.B f)
    (tagEq : p.tag = tag) (ho : p.out = rootSector t)
    (hLeaf : ∀ x : (restrictTo d p ι).Ω, ∀ l j,
      (p.pkt a (ι c)).leaf l j (x (a,c)) = (b.leaf.f (b.back (f x)) l).val j)
    (hOut : ∀ x j, (restrictTo d p ι).value a j c x = coeff1501 δ j (b.out (f x)))
    (ord : Ordered I t) (lab : labels tag t) (down : Downward G t d.depth)
    (D : Band) (w : L → ℕ) (B : L → Band) (H : ℝ) (k : ℕ)
    (hκ : 0 < κ) (hH : 0 ≤ H) (hU : H ≤ (G:ℝ)^300/3^depth t)
    (count : k ≤ Erdos366.CoordinateGate.total w t) (size : Erdos366.CoordinateGate.total w t ≤ max 1 (Fintype.card L))
    (cover : ∀ l, 0 < w l → physical1576 d g p a (ι c) l (B l) ∧
        Icc (D.lo*κ) (D.hi*κ) ⊆ Icc (B l).lo (B l).hi ∧ w l = 1) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ r s : ℕ,
    max 1 (Fintype.card L) + N - 1 ≤ r → r < s → N ≤ v.resPrime.val^(s-r) →
    D.hi*H ≤ top v.resPrime N r s ∧
    ∀ P R : Read Z.series (fun _ => (restrictTo d p ι).env),
    P.Realizes (fun i => (b.body (Z.series.lab i)).comap f) →
    P ≤ R → (restrictTo d p ι).markers.read Z ≤ R →
    ∀ j, jet1559 (restrictTo d p ι) Z g k r s D H ((restrictTo d p ι).value a j c) ≤ R := by
  filter_upwards [markerBatch1576 Z g D w d.depth (fun i => (B i).lo) (fun i => (B i).hi)
    ((G:ℝ)^300) H k hκ hH hU (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
    ord down count size (fun l h => ⟨(B l).pos,(cover l h).2.1⟩)] with N step
  refine ⟨step.1,?_⟩
  intro r s hr hs hp
  obtain ⟨ht,deliver⟩ := step.2 r s hr hs hp
  refine ⟨ht,?_⟩
  intro P R hpr hle hm j
  refine across1576 Z hf (Erdos366.SourceCost.body_at b.valid Z) P R _ hpr hle ?_
  intro Ω fin ne Γ x hx he hR
  let W := canonical Γ
  let y := sample Γ x
  let : ∀ l, Fintype ↥(b.leaf.L l) := b.leaf.fin
  let X := fun l i u => b.leaf.f (b.back (f (y i u))) l
  let z := fun i u => b.out (f (y i u))
  obtain ⟨ty,through⟩ := body1576 Z b Γ (fun i => f ∘ x i) he ord lab
  have mark : Leaves (fun J l => Marked Z (incl v) g W J (w l) (1/(2:ℝ)^d.depth l)
      (B l).lo (B l).hi (Real.exp (-((Real.log G)^2))) ((G:ℝ)^300) (X l)) t := by
    refine pass_leaves ?_ lab
    intro J l ht'
    change J = tag l at ht'
    subst J
    constructor
    · intro k
      have hty : (restrictTo d p ι).env.Typed (tag l) (fun x => (b.leaf.f (b.back (f x)) l).val k) :=
        fun _ _ e => (piece1505 b).ht l k (hf e)
      exact ⟨hR.assigns.typed (.of_forall fun _ => hty),hR.assigns.zero.map (fun _ => (piece1505 b).leaf l k ∘ f)⟩
    · intro pos
      refine ⟨(cover l pos).2.2,?_⟩
      intro k'
      have h := actualWindow1692 d Z g p ι a c l (B l) k' (cover l pos).1 y (hR.mono hm)
      rw [congrFun tagEq l] at h
      simp only [hLeaf] at h
      exact h
  refine (sees1559 (restrictTo d p ι) H D.lo D.hi k r s g _ ((restrictTo d p ι).typed a j c) y).mpr
    ⟨hR.assigns,?_⟩
  change HasCell211 Z p.out g k r s D.lo D.hi H W (fun i u => (restrictTo d p ι).value a j c (y i u))
  rw [ho]
  simp only [hOut]
  exact deliver (A := b.leaf.L) b.leaf.M X z mark ty through j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint1692
