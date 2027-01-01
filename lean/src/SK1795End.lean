import SK1780End
import SK1790End
import SK1791End
import SK1793End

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
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (g : Gal(E/ℚ))
open Erdos366.BaseChange Erdos366.RawPacket Erdos366.RemovalGate Erdos366.SourceCost
open Erdos366.PacketFamily Erdos366.ShadowField Erdos366.MarkerFee
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {t : Tree L Unit}
    (b : Cell1504 G δ tag I t)
open WindowPrice
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass)

def linked1795 : Prop :=
  let c : Padded d ⊕ Coord n S := Sum.inl (Sum.inl i)
  let z := p.pkt a (onX d c)
  ∃ f : z.Ω → b.Y, z.env.Local b.B f ∧
    (∀ w l j, z.leaf l j w = (b.leaf.f (b.back (f w)) l).val j) ∧
    (∀ w j, z.value j w = coeff1501 δ j (b.out (f w))) ∧
    ∃ U : Test E b.B, access1780 b U ∧
      ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
        (s : ℝ) (W : World Z.series) (y : W.Val (fun _ => z.Ω)),
        W.Sees (((tapped d p a (onX d c)).scale s).read Z) y →
        W.Sees ((U.scale s).read Z) (fun j u => f (y j u))

theorem one1795 (link : linked1795 d b p a i) (tagEq : p.tag = tag)
    (ho : p.out = rootSector t)
    (ord : Ordered I t) (lab : labels tag t) (down : Downward G t d.depth)
    (D : Band) (w : L → ℕ) (B : L → Band) (s T H : ℝ) (k : ℕ)
    (hκ : 0 < κ) (hs : 0 < s) (hT : 0 ≤ T) (lim : T ≤ s * (G:ℝ)^300)
    (hH : 0 ≤ H) (hU : H ≤ T/3^depth t)
    (count : k ≤ Erdos366.CoordinateGate.total w t)
    (size : Erdos366.CoordinateGate.total w t ≤ max 1 (Fintype.card L))
    (cover : ∀ l, 0 < w l →
      ((∃ J : Band, (l,g,J) ∈ p.current i ∧ (B l).lo = p.κ₀ * J.lo ∧
        (B l).hi = p.κ₀ * J.hi) ∧
        Icc (D.lo*κ) (D.hi*κ) ⊆ Icc (B l).lo (B l).hi) ∧ w l = 1) :
    let R := first d p
    let c : Padded d ⊕ Coord n S := Sum.inl (Sum.inl i)
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ m n : ℕ, max 1 (Fintype.card L) + N - 1 ≤ m →
      m < n → N ≤ v.resPrime.val^(n-m) →
      D.hi*H ≤ top v.resPrime N m n ∧
      ∀ j, jet1559 R Z g k m n D H (R.value a j c) ≤
        ((R.background.scale s) + own d p a i T).read Z := by
  intro R c
  obtain ⟨f,hf,leaf,out,U,hU',code⟩ := link
  filter_upwards [freely1793 Z g D w d.depth (fun l => (B l).lo) (fun l => (B l).hi)
    T H k hκ hH hU ord down count size (fun l h => ⟨(B l).pos,(cover l h).1.2⟩)] with N step
  refine ⟨step.1,?_⟩
  intro m n hm hn hp
  obtain ⟨ht,deliver⟩ := step.2 m n hm hn hp
  refine ⟨ht,?_⟩
  intro j
  refine Read.le_iff.mpr ?_
  intro W y hy
  rw [Test.read_add,World.sees_sup] at hy
  let Y := fun h u => y h u (a,c)
  have access := code Z s W Y (projected1791 d p (onX d) a c Z s y hy.1)
  obtain ⟨ty,through⟩ := hU' Z hs.le hT lim W (fun h u => f (Y h u)) access
  let : ∀ l, Fintype ↥(b.leaf.L l) := b.leaf.fin
  let X := fun l h u => b.leaf.f (b.back (f (Y h u))) l
  let z := fun h u => b.out (f (Y h u))
  have mark : Leaves (fun J l => Marked Z (incl v) g W J (w l) (1/(2:ℝ)^d.depth l)
      (B l).lo (B l).hi (Real.exp (-((Real.log G)^2))) T (X l)) t := by
    refine pass_leaves ?_ lab
    intro J l ht'
    change J = tag l at ht'
    subst J
    constructor
    · intro k'
      let x : R.Ω → 𝓞 E := fun w => (b.leaf.f (b.back (f (w (a,c)))) l).val k'
      have hty : R.env.Typed (tag l) x := fun _ _ e => (piece1505 b).ht l k' (hf (e (a,c)))
      exact ⟨hy.1.assigns.typed (.of_forall fun _ => hty),hy.1.assigns.zero.map (fun _ => x)⟩
    · intro pos
      refine ⟨(cover l pos).2,?_⟩
      intro k'
      have h := own1790 d Z g p a i T l (B l) k' (cover l pos).1.1 y hy.2
      rw [congrFun tagEq l] at h
      exact h.congr (.of_forall fun j => funext fun u => by
        dsimp only [X,Y]
        rw [show (p.pkt a (onX d c)).leaf l k' (y j u (a,c)) =
          (b.leaf.f (b.back (f (y j u (a,c)))) l).val k' from leaf _ _ _]
        rfl)
  refine (sees1559 R H D.lo D.hi k m n g _ (R.typed a j c) y).mpr
    ⟨hy.1.assigns,?_⟩
  change HasCell211 Z p.out g k m n D.lo D.hi H W (fun h u =>
    (p.pkt a (onX d c)).value j (Y h u))
  have val : (fun h u => (p.pkt a (onX d c)).value j (Y h u)) =
      (fun h u => coeff1501 δ j (z h u)) := funext fun h => funext fun u => out (Y h u) j
  rw [val,ho]
  exact deliver (A:=b.leaf.L) b.leaf.M X z mark ty through j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.linked1795
#print axioms Erdos366.Skeleton.Neutral.one1795
