import CR11Approx
import CR11Realize
import CR11Schedule
namespace Erdos366.FixedTaps
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BillIdentity WindowPrice
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
open Erdos366.MixedGate
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {Λ : Type} {Z : Type} [AddCommGroup Z] {V : Λ → Type} [∀ w, AddCommGroup (V w)]

/-- A concrete zero-budget realization, simultaneously for every laboratory.
The output code depends only on the fixed, typed maps. -/
theorem tracked_exact (B : Test E A) {I : Λ → Sector}
    (g : ∀ w, Z →+ V w) (z : X → Z) (h : ∀ w, A.Typed (I w) (g w ∘ z))
    (d : Λ → ℝ) (l : List Λ) :
    ∃ codes : ∀ w, Table E A (I w) (g w ∘ z),
    ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (m : List (Mark E A)),
      Tracked L B (tapList codes d l) m 0
        (Asymptotic.st (mixed L (baseAfter L B) g d l (fun _ => z ∘ Prod.fst)
          (askAt L m (fun _ => Prod.fst)))) := by
  let codes := fun w => Classical.choice (table_exists E (h w))
  refine ⟨codes,?_⟩
  intro v κ L m
  exact Tracked.intro Chain.start (by simp) codes g d l (fun _ => z ∘ Prod.fst)
    (fun _ _ _ _ _ => Iff.rfl) m

variable {β K : Type} [Fintype β]

/-- Recognize the actual terminal expression, with precisely the deductions
for the displayed schedule. No equality of terminal prices is a premise. -/
theorem tracked_schedule {B : Test E A} (L : ScaledModel v κ)
    {P Q : L.ι → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx L.series P} {Γ : Ctx L.series Q}
    {j : ∀ i, Q i → X × (Internal.Read.rep (B.read L)).P.Y i}
    {a : Asymptotic L.U} {b : ℝ}
    (path : Chain (baseAfter L B) Γ j a) (bound : a ≤ Asymptotic.const L.U b)
    {Y : Λ → Type} {I : Λ → Sector} {f : ∀ w, X → Y w}
    (codes : ∀ w, Table E A (I w) (f w)) (g : ∀ w, Z →+ V w)
    (d : Λ → ℝ) (l : List Λ) (y : ∀ i, Q i → Z)
    (same : SameOn L f l (fun i => Prod.fst ∘ j i) g y)
    {G : ℕ} {tag : β → Sector} {c : β → ℝ} {ε : ℝ}
    {R₀ : K → List (Entry β E)} {R : List (Entry β E)}
    (p : Plan A G tag c ε R₀ R) (leaves : K → LeafData E G tag Δ)
    (order : List K) (u : ∀ i, Q i → P i)
    (agree : ∀ r ∈ order, ∀ z ∈ expand (batch G) (R₀ r ++ R), ∀ i (q : Q i),
      (((leaves r).f i (u i q)) z.1.leaf).val z.2 =
        p.coord r z.1.leaf (j i q).1 z.2) :
    Tracked L B (tapList codes d l) (p.marks order) b
      (Asymptotic.st (terminal L.series (V := fun w _ => V w) (fun w _ => g w) d
        ((l.map Sum.inr : List (Request L.series Q ⊕ Λ)) ++
          ((schedule L leaves c ε R₀ R order).map (Erdos366.ReadingGate.along u)).map
            (Sum.inl (β := Λ))) Γ (fun _ => id) y - Γ.price -
        (order.map fun r => deductions L (batch G) tag c ε (R₀ r ++ R)).sum)) := by
  have h := Tracked.intro path bound codes g d l y same (p.marks order)
  rw [← schedule_eq L p leaves order u (fun i => Prod.fst ∘ j i) agree] at h
  unfold mixed at h
  rw [bill_identity,schedule_deductions] at h
  exact h

variable {Y : Type} [Finite Y] [Nonempty Y] {D : Env Y} [Fintype K]

/-- Two tracked realizations suffice. The common normalization charges
each extension once. The fixed tests and lists precede all laboratories. -/
theorem tracked_cold (S : WindowPrice.System E)
    {tag : β → Sector} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}
    {c : β → ℝ} {G n : ℕ} {M ε C B η ω ρ ρ' : ℝ}
    {b o : Test E A} {b' o' : Test E D} {l : List (Mark E A)} {l' : List (Mark E D)}
    (hκ : 0 < κ) (hb : b.Taps) (hb' : b'.Taps)
    (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hB : 0 ≤ B)
    (pos : 0 < (Fintype.card K:ℝ) * batch G * ω)
    (pairs : ∀ L : ScaledModel v κ, ∃ a a' H,
      Paired tag R₀ R c G n M κ ε C B η ω a a' H ∧
      Tracked L b o l (((Fintype.card K:ℝ) * batch G * ω) * ρ) a ∧
      Tracked L b' o' l' (((Fintype.card K:ℝ) * batch G * ω) * ρ') a') :
    netCost S.C b (o + tests l) (∑ i, capacity (batch G) tag ε (R₀ i))
      ((Fintype.card K:ℝ) * batch G * ω) ≤
    netCost S.C b' (o' + tests l') (∑ i, capacity (batch G) tag ε (R₀ i ++ R))
      ((Fintype.card K:ℝ) * batch G * ω) + (loss G n C B η ε + (ρ + ρ')) +
    κ * ((o + tests l).fee / v.place.weight) / ((Fintype.card K:ℝ) * batch G * ω) := by
  obtain ⟨L₀⟩ := (S.W_transfer v hκ).nonempty
  obtain ⟨_,_,_,_,p,q⟩ := pairs L₀
  apply approx_cold S hκ hb (tracked_taps p) hb' (tracked_taps q) he hn hw hB pos
  intro L
  obtain ⟨a,a',H,pair,P,Q⟩ := pairs L
  refine ⟨a,a',H,pair,?_⟩
  have left := (abs_le.mp (tracked_bound P)).1
  have right := (abs_le.mp (tracked_bound Q)).2
  linarith only [left,right]

end
end Erdos366.FixedTaps
