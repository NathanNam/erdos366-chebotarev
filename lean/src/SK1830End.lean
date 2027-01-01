import SK1829End
import CW11Family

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


omit [IsGalois ℚ E]
open Erdos366.DigitLifts
open Erdos366.BatchGate (Split)
open Erdos366.PacketFamily
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate
section
variable {E : Type} [Field E] [NumberField E] {β K X : Type}
    [Fintype β] [Fintype K] {G : ℕ} {tag : β → Sector} {A : Env X}
    {v : FinPlace E} {κ : ℝ}

/-- The digit environment is fixed before the place and the model. -/
abbrev digits1830 (K : Type) [Fintype K] (G : ℕ) (tag : β → Sector) (m : β → Section1817 E) :=
  fieldOf K (batch G) tag (fun l => (m l).A)

variable [Fintype X] [Nonempty X]

/-- Use the product presentation needed by Expanded, keeping the
letter maps definitionally equal to those on the single base. -/
def with_digits1830 (m : β → Section1817 E)
    (d : Erdos366.TwoCuts.Leaves E G tag (A.prod (digits1830 K G tag m)))
    (L : ScaledModel v κ) :
    LeafData E G tag ((Ctx.base L.series (fun _ => A)).prod
      (zeroDigits L.series K (batch G) tag (fun l => (m l).A))) where
  M := d.M
  L := d.L
  fin := d.fin
  ne := d.ne
  a := d.a
  hm := d.hm
  ha := d.ha
  hl := d.hl
  f := fun _ => d.f
  loc := .of_forall fun _ => d.loc
  zero := by
    change AtZero ((Ctx.base L.series (fun _ => A)).prod
      (Ctx.base L.series (fun _ => digits1830 K G tag m))) (fun _ => d.f)
    rw [base_prod L A (digits1830 K G tag m)]
    exact (d.data L).zero
end
variable {E : Type} [Field E] [NumberField E] {G : ℕ}
    {β K X : Type} [Fintype β] {tag : β → Sector} {A : Env X} {t : Tree β Unit}
variable [Fintype X] [Nonempty X] [Fintype K] {I : Sector}
    {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}
    {j : Y → X} {b : Family Y} {δ : 𝓞 E} {hb : 0 < batch G}
open Erdos366.ImageGate Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate
variable [Nonempty K] {Z : Type} [Fintype Z] [Nonempty Z]
  {D n : ℕ} {v₀ : FinPlace E} {ξ ε M C U η : ℝ} {m : β → Section1817 E}
  {R₀ : K → List (Entry β E)} {R : List (Entry β E)} {c : β → ℝ}
  {B' : Env Z} {b' : Family Z}
  {k : Z → X × Erdos366.DigitPrice.Box K (batch G) (fun l => (m l).A)}
  {ds : K → Erdos366.TwoCuts.Leaves E G tag A}
  {ns : K → Erdos366.TwoCuts.Leaves E G tag (A.prod (digits1830 K G tag m))}
  {y : Y → K → Extension (batch G) δ} {z : Z → K → Extension (batch G) δ}

theorem paired1830 (L : ScaledModel v₀ ξ)
    (lhs : Side ds hb δ I t B j b y) (rhs : Side ns hb δ I t B' k b' z)
    (ex : ∀ a, Enlarged1821 m a ((ds a).data L) (with_digits1830 m (ns a) L))
    (clear : ∀ sp : Split E v₀.resPrime.val, ∀ a l,
      clear1817 sp (over v₀) (used R l) (m l) ((ds a).L l))
    (rate : Adequate E D G n C)
    (hd : depth t ≤ D) (hj : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (ht : Ordered I t) (tagged : labels tag t)
    (step : Step1821 v₀ ξ G R c ε M m) (he : 0 ≤ ε)
    (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (top : ∀ s ∈ R, s.height = marker G)
    (num : (R.length:ℝ) ≤ U*G)
    (wt : ∀ s ∈ R, (tag s.leaf).mass ≤ (rootSector t).mass * U)
    (period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v₀.resPrime.val + η)
    (growth : Growth n G v₀.resPrime.val (rootSector t).mass tag ε R₀)
    (order : List K) (all : ∀ a, a ∈ order) (size : order.length = Fintype.card K)
    {Λ : Type} {V : Λ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module (𝓞 E) (V l)]
    (ok : ∀ l, Admits (V l)) (good : ∀ l, Allowed v₀.resPrime.val (V l))
    (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] V l)
    (d : Λ → ℝ) (hh : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ) :
    ∃ H, Paired1829 tag R₀ R c G n M ξ ε C U η (rootSector t).mass
      (Asymptotic.st (mixed L (Erdos366.TwoCuts.actual L B b)
        (fun w => (φ w).toAddMonoidHom) d l (fun _ => y)
        ((schedule L (fun a => (ds a).data L) c ε R₀ [] order).map
          (Erdos366.ReadingGate.along (fun _ => j)))))
      (Asymptotic.st (mixed L (Erdos366.TwoCuts.actual L B' b')
        (fun w => (φ w).toAddMonoidHom) d l (fun _ => z)
        ((schedule L (fun a => with_digits1830 m (ns a) L) c ε R₀ R order).map
          (Erdos366.ReadingGate.along (fun _ => k))))) H := by
  let Γ := Ctx.base L.series (fun _ => A)
  let F := zeroDigits L.series K (batch G) tag (fun l => (m l).A)
  let old := fun a => (ds a).data L
  let new := fun a => with_digits1830 m (ns a) L
  obtain ⟨ready,earlyQ,fastQ,height,lim⟩ := rate
  obtain ⟨left,sh⟩ := lhs.2.2 L
  obtain ⟨right,sh'⟩ := rhs.2.2 L
  obtain ⟨W,fw,nw,Ω,r,v,cr,cv,sq⟩ := join_fixed L left right
  have ej := left.1
  have eb : (Γ.prod F).Ext (Erdos366.TwoCuts.actual L B' b') (fun _ => k) := by
    change ((Ctx.base L.series (fun _ => A)).prod
      (Ctx.base L.series (fun _ => digits1830 K G tag m))).Ext _ _
    rw [base_prod L A (digits1830 K G tag m)]
    exact right.1
  have oldext := (Γ.prod_ext_left F).trans (((independent_replay left F).1).trans cr.extension)
  have newext := eb.trans cv.extension
  have comm : ∀ᶠ i in L.U, ∀ w, j (r i w).1 = (k (v i w)).1 := by
    filter_upwards [sq] with i h
    intro w
    exact congrArg Prod.fst (congrFun h.commute w)
  have dec : Decodes1821 L Γ K G tag m new R c ε :=
    decoding1821 (Z := L) (P := fun _ => X) (Γ := Γ)
      (tag := tag) (K := K) (earlyQ _ v₀.resPrime.property M step.choose_spec.1) step old new clear ex
  have paid : restores1825 L Γ K G tag m old new R c ε M n C :=
    list1825 (Z := L) (Γ := Γ) fastQ step he old new ex dec
  have bills := charges (κ := K) (t := t) finrank_pos hb hd hj (coord_card E G)
    (s := 1) zero_le_one ready cr
  have fees := charges (κ := K) (t := t) finrank_pos hb hd hj (coord_card E G)
    (s := 1) zero_le_one ready cv
  let o : K → ∀ _i : L.ι, Y → Extension (batch G) δ := fun a _ w => y w a
  let p : K → ∀ _i : L.ι, Z → Extension (batch G) δ := fun a _ w => z w a
  have images := @mixed_images1826 E _ _ β K _ _ G tag m v₀ ξ L
    (fun _ => X) W (fun _ => inferInstance) (fun _ => inferInstance) fw nw Γ Ω I t
    R M ε c step old new ex dec
    (fun i => j ∘ Prod.fst ∘ r i) (fun i => k ∘ v i)
    oldext newext comm hb δ tagged ht (L.b ∘ Prod.fst) (L.tendsto_b.comp L.tendsto_fst)
    (fun a i => o a i ∘ Prod.fst ∘ r i) (fun a i => p a i ∘ v i) (marker G)
    (fun a => keep_shadow (keep_shadow (sh a)
      ((Erdos366.TwoCuts.actual L B b).prod_ext_left F)) cr.extension)
    (fun a => keep_shadow (sh' a) cv.extension) (lim _ hd).le
  exact ⟨_,Paired1829.intro (I := I) (y := o) (z := p) (j := fun _ => j) (b := fun _ => k)
    old new (charge_digits bills) fees (sq.mono fun _ h => h.commute) newext
    dec paid images height sep ej eb (fun a => ⟨_,sh a⟩) (fun a => ⟨_,sh' a⟩)
    step top num wt period growth order all size ok good φ d hh l⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.digits1830
#print axioms Erdos366.Skeleton.Neutral.with_digits1830
#print axioms Erdos366.Skeleton.Neutral.paired1830
