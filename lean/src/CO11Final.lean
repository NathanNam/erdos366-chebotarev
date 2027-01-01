import CO11Joint
namespace Erdos366.LinearGate
noncomputable section
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open Erdos366.MixedGate
open Erdos366.RemovalGate


open Erdos366.DigitPrice Erdos366.RegisterGate
open Erdos366.SplitDigits
open Erdos366.RestoreGate

/-- The comparison inputs, marker restoration and the linear-image paragraph
on the SAME choice of alphabets, shadows and projections, uniformly in tests. -/
theorem linear_images (A₀ : ℝ) (n₀ : ℕ) (E : Type) [Field E] [NumberField E] (D : ℕ) (C : ℝ) :
    ∀ᶠ G : ℕ in atTop, Ready D (finrank ℚ E) G C ∧
    0 ≤ testTop G ∧ testTop G ≤ marker G ∧
    ∀ (S : Finset ℕ) (q : ℕ), 0 < q → q ∉ S → log q ≤ 2*(log G)^3 →
    ∀ {Z : Type} [Fintype Z] (A : Sites (𝓞 E) Z (batch G)),
      (∀ σ : E →+* ℂ,
        ‖σ A.delta‖ ≤ (((∏ p ∈ insert q S, p^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) →
    ∀ {β : Type} [Fintype β] {t : Tree β Unit} {I : Sector} (tag : β → Sector),
    depth t ≤ D → Centered (radius G) (rootSector t) → Ordered I t → labels tag t →
    ∀ {v₀ : FinPlace E} {ξ : ℝ} (L : ScaledModel v₀ ξ) {P : L.ι → Type}
      [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx L.series P),
      (∃ d : L.ι → ℝ, Tendsto d (L.U : Filter L.ι) atTop) →
      ∀ s : ℝ, 0 ≤ s →
      ∀ {κ : Type} [Fintype κ] [Nonempty κ] (old : κ → LeafData E G tag Γ),
      let R := Extension (batch G) A.delta
      let B := table A.pos A.delta (frame E)
      ∃ (Q : L.ι → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
        (Δ : Ctx L.series Q) (j : ∀ i, Q i → P i) (y : κ → ∀ i, Q i → R),
        Γ.Ext Δ j ∧
        (∀ a, Shadow Δ I (fun n i => signals B (old a) n i ∘ j i) t (s*marker G) (y a)) ∧
        ∀ m : β → Multiplier E,
        let K := fun l => Residue (m l)
        let U := Box κ (batch G) K
        let F := zeroDigits L.series κ (batch G) tag K
        let J := fun i => Prod.map (j i) (@id U)
        (∀ h : ℝ, digitAmount κ (batch G) tag K h /
            ((Fintype.card κ : ℝ) * batch G * (rootSector t).mass) =
          h * ∑ l, ((tag l).mass / (rootSector t).mass) * log (Fintype.card (K l))) ∧
        ∃ (new : κ → LeafData E G tag (Γ.prod F))
          (V : L.ι → Type) (_ : ∀ i, Finite (V i)) (_ : ∀ i, Nonempty (V i))
          (Ξ : Ctx L.series V) (k : ∀ i, V i → P i × U) (z : κ → ∀ i, V i → R)
          (W : L.ι → Type) (_ : ∀ i, Finite (W i)) (_ : ∀ i, Nonempty (W i))
          (Ω : Ctx L.series W) (r : ∀ i, W i → Q i × U) (v : ∀ i, W i → V i),
          (∀ a, Expanded m a (old a) (new a)) ∧
          (Γ.prod F).Ext (Δ.prod F) J ∧ (Γ.prod F).Ext Ξ k ∧
          (Δ.prod F).Ext Ω r ∧ Ξ.Ext Ω v ∧
          (∀ᶠ i in L.U, FibreSquare ((Δ.prod F).A i) (Ξ.A i) (Ω.A i) (J i) (k i) (r i) (v i)) ∧
          (∀ a, Shadow (Δ.prod F) I (fun n i => signals B (old a) n i ∘ j i ∘ Prod.fst)
              t (s*marker G) (fun i => y a i ∘ Prod.fst) ∧
            Shadow Ω I (fun n i => signals B (old a) n i ∘ j i ∘ Prod.fst ∘ r i)
              t (s*marker G) (fun i => y a i ∘ Prod.fst ∘ r i)) ∧
          (∀ a, Shadow Ξ I (fun n i => signals B (new a) n i ∘ k i) t (s*marker G) (z a) ∧
            Shadow Ω I (fun n i => signals B (new a) n i ∘ k i ∘ v i)
              t (s*marker G) (fun i => z a i ∘ v i)) ∧
          Charges κ t G s C (Δ.prod F) Ω r ∧ Charges κ t G s C Ξ Ω v ∧
          Account κ t G s C tag K Δ Ω r ∧
          ∀ (extra : List (Entry β E)) (c : β → ℝ) (ε M : ℝ),
            Step v₀ ξ G extra c ε M m →
            Decodes L Γ κ G tag m new extra c ε ∧
            NoExtra L Γ κ G tag m new extra c ε ∧
            (0 ≤ ε → Restores L Γ κ G tag m old new extra c ε M n₀ A₀) ∧
            Images L Γ Ω κ G tag t m A.delta new (fun i => k i ∘ v i)
              (fun a i => y a i ∘ Prod.fst ∘ r i) (fun a i => z a i ∘ v i)
              extra c ε (s*marker G) ∧
            Allowed v₀.resPrime.val (𝓞 E) ∧
            (∀ (U : Type) [AddCommGroup U] [Finite U],
              Nat.Coprime (Nat.card U) v₀.resPrime.val → Allowed v₀.resPrime.val U) ∧
            ∀ h : ℝ, digitAmount κ (batch G) tag K h /
              ((Fintype.card κ : ℝ) * batch G * (rootSector t).mass) =
              h * ∑ l, ((tag l).mass / (rootSector t).mass) *
                ((used extra l).card * log v₀.resPrime.val) := by
  filter_upwards [restore_markers A₀ n₀ E D C,deep D] with G hg rate
  refine ⟨hg.1,test_nonneg G,rate.1,?_⟩
  intro S q hq ho hqg Z _ A bd β _ t I tag hd hj ord tags v₀ ξ L P fp np Γ div s hs κ fk nk old R B
  obtain ⟨Q,fq,nq,Δ,j,y,ext,sh,nextStep⟩ :=
    hg.2 S q hq ho hqg A bd tag hd hj ord tags L Γ div s hs old
  refine ⟨Q,fq,nq,Δ,j,y,ext,sh,?_⟩
  intro m K U F J
  obtain ⟨amount,new,V,fv,nv,Ξ,k,z,W,fw,nw,Ω,r,v,ex,e₁,e₂,e₃,e₄,sq,left,right,b₁,b₂,bill,cost⟩ :=
    nextStep m
  refine ⟨amount,new,V,fv,nv,Ξ,k,z,W,fw,nw,Ω,r,v,ex,e₁,e₂,e₃,e₄,sq,left,right,b₁,b₂,bill,?_⟩
  intro extra c ε M step
  obtain ⟨dec,free,back,amt⟩ := cost extra c ε M step
  refine ⟨dec,free,back,?_,literal_target v₀.resPrime.property.pos,
    (fun _ _ _ cop => finite_target cop),amt⟩
  obtain ⟨co,hco⟩ := div
  have oldext := (Γ.prod_ext_left F).trans (e₁.trans e₃)
  have newext := e₂.trans e₄
  have comm : ∀ᶠ i in L.U, ∀ w, j i (r i w).1 = (k i (v i w)).1 := by
    filter_upwards [sq] with i hs
    intro w
    exact congrArg Prod.fst (congrFun hs.commute w)
  exact @LinearGate.joint E _ _ β κ _ _ G tag m v₀ ξ L P W fp np fw nw Γ Ω I t
    extra M ε c step old new ex dec
    (fun i => j i ∘ Prod.fst ∘ r i) (fun i => k i ∘ v i)
    oldext newext comm A.pos A.delta tags ord co hco
    (fun a i => y a i ∘ Prod.fst ∘ r i) (fun a i => z a i ∘ v i) (s*marker G)
    (fun a => (left a).2) (fun a => (right a).2) (rate.2 _ hd).le

end
end Erdos366.LinearGate
