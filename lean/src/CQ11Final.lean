import CQ11Bill
import CQ11Cold
import CQ11Register
namespace Erdos366.BillIdentity
open Erdos366.ReturnGate
open Erdos366.DualGate Erdos366.ReadingGate Erdos366.LinearGate Erdos366.JointCost Erdos366.MarkerGate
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


/-- Replace both charges in the produced witnesses by the terminal
joint price less the actual background and the full register seed sum.
The two extensions may differ. This asserts no identification with an
externally specified test price. -/
theorem price_pairs (A₀ : ℝ) (n₀ : ℕ) (E : Type) [Field E] [NumberField E] (D : ℕ) (C : ℝ) :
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
      ∀ {κ : Type} [Fintype κ] [Nonempty κ] (old : κ → LeafData E G tag Γ),
      ∀ (m : β → Multiplier E) (R₀ : κ → List (Entry β E)) (R : List (Entry β E))
        (c : β → ℝ) (ε M B η : ℝ),
        Step v₀ ξ G R c ε M m → 0 ≤ ε →
        (∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r) →
        (∀ r ∈ R, r.height = marker G) → (R.length:ℝ) ≤ B*G →
        (∀ r ∈ R, (tag r.leaf).mass ≤ (rootSector t).mass * B) →
        (∀ l, ∀ g ∈ used R l, nominal R l g ≤ log v₀.resPrime.val + η) →
        Growth n₀ G v₀.resPrime.val (rootSector t).mass tag ε R₀ →
        ∀ order : List κ, (∀ a, a ∈ order) → order.length = Fintype.card κ →
        let U := Box κ (batch G) (fun l => Residue (m l))
        let F := zeroDigits L.series κ (batch G) tag (fun l => Residue (m l))
        let Y := Extension (batch G) A.delta
        let T₀ := table A.pos A.delta (frame E)
        ∃ (Q : L.ι → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
          (Θ : Ctx L.series Q) (j : ∀ i, Q i → P i) (y : κ → ∀ i, Q i → Y)
          (new : κ → LeafData E G tag (Γ.prod F))
          (V : L.ι → Type) (_ : ∀ i, Finite (V i)) (_ : ∀ i, Nonempty (V i))
          (Ξ : Ctx L.series V) (k : ∀ i, V i → P i × U) (z : κ → ∀ i, V i → Y),
          Γ.Ext Θ j ∧ (Γ.prod F).Ext Ξ k ∧ (∀ a, Expanded m a (old a) (new a)) ∧
          (∀ a, Shadow Θ I (fun n i => signals T₀ (old a) n i ∘ j i) t (1 * marker G) (y a)) ∧
          (∀ a, Shadow Ξ I (fun n i => signals T₀ (new a) n i ∘ k i) t (1 * marker G) (z a)) ∧
          ∀ {Λ : Type} {T : Λ → Type} [∀ l, AddCommGroup (T l)] [∀ l, Module (𝓞 E) (T l)],
          (∀ l, Admits (T l)) → (∀ l, Allowed v₀.resPrime.val (T l)) →
          ∀ (φ : ∀ l, (κ → Extension (batch G) A.delta) →ₗ[𝓞 E] T l) (d : Λ → ℝ),
            (∀ l, 0 ≤ d l ∧ d l ≤ testTop G) → ∀ l : List Λ,
            Paired tag R₀ R c G n₀ M ξ ε C B η (rootSector t).mass
              (Asymptotic.st (terminal L.series (V := fun w _ => T w)
                (fun w _ => (φ w).toAddMonoidHom) d
                ((l.map Sum.inr : List (Request L.series Q ⊕ Λ)) ++
                  ((schedule L old c ε R₀ [] order).map (along j)).map (Sum.inl (β := Λ)))
                Θ (fun _ => id) (fun i w a => y a i w) - Θ.price -
                  (order.map fun a => deductions L (batch G) tag c ε (R₀ a ++ [])).sum))
              (Asymptotic.st (terminal L.series (V := fun w _ => T w)
                (fun w _ => (φ w).toAddMonoidHom) d
                ((l.map Sum.inr : List (Request L.series V ⊕ Λ)) ++
                  ((schedule L new c ε R₀ R order).map (along k)).map (Sum.inl (β := Λ)))
                Ξ (fun _ => id) (fun i w a => z a i w) - Ξ.price -
                  (order.map fun a => deductions L (batch G) tag c ε (R₀ a ++ R)).sum))
              ((rootSector t).width (fun _ => testTop G) * Real.log (outputs z).ncard +
                (order.map fun a => capacity (batch G) tag ε (R₀ a ++ R)).sum) := by
  filter_upwards [produce A₀ n₀ E D C] with G hg
  refine ⟨hg.1,hg.2.1,hg.2.2.1,?_⟩
  intro S q hq ho hqg Z _ A bd β _ t I tag hd hj ord tags v₀ ξ L P fp np Γ div κ fk nk old m R₀ R c ε M B η step he sep top num wt period growth order all size
  obtain ⟨Q,fq,nq,Θ,j,y,new,V,fv,nv,Ξ,k,z,ej,eb,ex,sh,sh',pair⟩ :=
    hg.2.2.2 S q hq ho hqg A bd tag hd hj ord tags L Γ div old m R₀ R c ε M B η
      step he sep top num wt period growth order all size
  intro U F Y T₀
  refine ⟨Q,fq,nq,Θ,j,y,new,V,fv,nv,Ξ,k,z,ej,eb,ex,sh,sh',?_⟩
  intro Λ T _ _ ok good φ d hh l
  have h := pair ok good φ d hh l
  rw [bill_identity, schedule_deductions, bill_identity, schedule_deductions] at h
  exact h

end
end Erdos366.BillIdentity
