import SK1821Instances
import SK1820End
import CW11Read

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


/- The residue readings follow CW11Read and CM11Step. The allowed-input
condition replaces the requirement that the scalar generate the digit ideal. -/
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Beal.Cone.Proof
open Erdos366.RawPacket Erdos366.BaseChange
open Erdos366.DigitPrice Erdos366.LeafScale Erdos366.TapPrice Erdos366.RemovalGate
open Erdos366.ShadowGate
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
omit [IsGalois ℚ E]

section
variable {β κ : Type} [Fintype β] [Fintype κ]
    {G : ℕ} {tag : β → Sector}
    {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}

/-- Both alphabets are on one specified base. Each new alphabet is the
whole image, and the letter map evaluates the displayed affine formula. -/
def Enlarged1821 (p : β → Section1817 E) (a : κ) (old : LeafData E G tag Γ)
    (new : LeafData E G tag (Γ.prod (zeroDigits T κ (batch G) tag (fun l => (p l).A)))) :=
  new.M = old.M ∧
  (∀ l, new.L l = Set.range (combine1817 (p l) (old.L l))) ∧
  ∀ i w l j, (new.f i w l).val j =
    (p l).value * (old.f i w.1 l).val j + (p l).lift (w.2 a l j)
end

open Erdos366.SplitDigits
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
omit [IsGalois ℚ E]
variable {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val
open Erdos366.MarkerGate Erdos366.RegisterGate
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.LeafScale
open Erdos366.RemovalGate Erdos366.ShadowGate
variable {β K : Type} [Fintype β] [Fintype K] {G : ℕ}
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

def Step1821 (v : FinPlace E) (κ : ℝ) (G : ℕ) (R : List (Entry β E))
    (c : β → ℝ) (ε M : ℝ) (m : β → Section1817 E) :=
  ∃ sp : Split E v.resPrime.val, 0 < M ∧ κ = M * Real.exp ((G:ℝ)/2) ∧
  (∀ l, 0 < c l) ∧
  (∀ r ∈ R, marker G ≤ r.height ∧ ∀ u ∈ bandOf c ε r, u ≤ M) ∧
  (∀ l, ready1817 sp (over v) (used R l) (m l)) ∧
  ∀ l, ∀ g ∈ used R l, LogPeriod v.resPrime.val
    (matching R l g (marker G)) c ε

def Decodes1821 (Z : ScaledModel v κ) {P : Z.ι → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    (Γ : Ctx Z.series P) (K : Type) [Fintype K] (G : ℕ)
    (tag : β → Sector) (m : β → Section1817 E)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))))
    (R : List (Entry β E)) (c : β → ℝ) (ε : ℝ) :=
  ∀ {Q : Z.ι → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Δ : Ctx Z.series Q) (j : ∀ i, Q i → P i × Box K (batch G) (fun l => (m l).A)),
    (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))).Ext Δ j →
    ∀ R₀ : K → List (Entry β E),
    (∀ a, Loaded Z (incl v) (new a).L tag c ε (R₀ a ++ R) Δ (fun i => (new a).f i ∘ j i)) →
    let b := observeDigits Z.series K (batch G) (fun l => (m l).A) (marker G)
    Δ.Supplies b.probe (fun i => b.port i ∘ Prod.snd ∘ j i)

theorem class_read1821 (sp : Split E p) {s : Finset Gal(E/ℚ)}
    {m : Section1817 E} (gen : ready1817 sp (over v) s m)
    {d : ℕ} (L : Set (Fin d → 𝓞 E))
    (clear : clear1817 sp (over v) s m L)
    (x : ∀ i, Q i → ↥L × (Fin d → m.A)) (k : Fin d)
    (obs : ∀ g ∈ s, Δ.At (X := fun _ => ZMod p) (fun _ => up t)
      (fun i w => coord sp (over v) g (combine1817 m L (x i w) k))) :
    Δ.At (X := fun _ => m.A) (fun _ => up t) (fun i w => (x i w).2 k) := by
  obtain ⟨r,hr⟩ := decode1817 sp (over v) s m gen L clear
  have all := (Ctx.at_pi (Γ := Δ) (s := fun _ => up t) (X := fun (_ : ↥s) _ => ZMod p)
    (x := fun i w g => coord sp (over v) g.val (combine1817 m L (x i w) k))).mpr
    (fun g => obs _ g.property)
  exact (all.map (Y := fun _ => m.A) (fun _ => r)).congr
    (.of_forall fun i => funext fun w => hr (x i w) k)

/-- Each packet reads the same extra register. The old lists can differ. -/
theorem tuple_read1821 (sp : Split E p) (hk : 0 ≤ κ)
    (hc : ∀ l, 0 < c l) {s : β → Finset Gal(E/ℚ)}
    {m : β → Section1817 E} (gen : ∀ l, ready1817 sp (over v) (s l) (m l))
    (cv : ∀ l, ∀ g ∈ s l, Covered p κ t R c ε l g)
    (old : K → LeafData E G tag Γ)
    (clear : ∀ a l, clear1817 sp (over v) (s l) (m l) ((old a).L l))
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))))
    (ex : ∀ a, Enlarged1821 m a (old a) (new a))
    {j : ∀ i, Q i → P i × Box K (batch G) (fun l => (m l).A)}
    (ext : (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))).Ext Δ j)
    (h : ∀ a, Loaded Z (incl v) (new a).L tag c ε R Δ (fun i => (new a).f i ∘ j i)) :
    let b := observeDigits Z.series K (batch G) (fun l => (m l).A) t
    Δ.Supplies b.probe (fun i => b.port i ∘ Prod.snd ∘ j i) := by
  intro b
  apply Ctx.supplies_tap.mpr
  refine (Ctx.at_pi (X := fun (_ : K) _ => ∀ l, Fin (batch G) → (m l).A)
    (x := fun i w => (j i w).2)).mpr fun a => ?_
  refine (Ctx.at_pi (X := fun l _ => Fin (batch G) → (m l).A)
    (x := fun i w => (j i w).2 a)).mpr fun l => ?_
  refine (Ctx.at_pi (X := fun (_ : Fin (batch G)) _ => (m l).A)
    (x := fun i w => (j i w).2 a l)).mpr fun k => ?_
  let _ : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite (Q i)
  let _ := (new a).fin
  let _ := (new a).ne
  have hz := (new a).zero
  unfold AtZero at hz
  have letter := (Erdos366.RawLetters.letters_iff (Γ := Δ)
    (A := fun l => ↥((new a).L l)) (tag := tag)
    (f := fun i => (new a).f i ∘ j i)).mp
    ⟨(new a).loc.ext ext, hz.ext ext⟩ l
  refine class_read1821 sp (gen l) ((old a).L l) (clear a l)
    (fun i w => ((old a).f i (j i w).1 l,(j i w).2 a l)) k ?_
  intro g hg
  have tap := residue_tap sp hk hc (h a) l g k (cv l g hg) letter.1 letter.2
  apply tap.congr
  exact .of_forall fun i => funext fun w =>
    congrArg (coord sp (over v) g) ((ex a).2.2 i (j i w) l k)

theorem decoding1821 {m : β → Section1817 E} {M : ℝ}
    (small : M * marker G < M * Real.exp ((G:ℝ)/2) * Real.log p)
    (hyp : Step1821 v κ G R c ε M m)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => (m l).A))))
    (clear : ∀ sp : Split E p, ∀ a l, clear1817 sp (over v) (used R l) (m l) ((old a).L l))
    (ex : ∀ a, Enlarged1821 m a (old a) (new a)) :
    Decodes1821 Z Γ K G tag m new R c ε := by
  obtain ⟨sp,hm,hk,hc,top,gen,covers⟩ := hyp
  have pos : 0 ≤ κ := by rw [hk]; positivity
  rw [← hk] at small
  intro Q _ _ Δ j ext R₀ loaded
  apply tuple_read1821 (R := R) (ε := ε) sp pos hc gen _ old (clear sp) new ex ext
  · exact fun a r hr k => loaded a r (List.mem_append_right _ hr) k
  · intro l g hg
    refine ⟨to_cover v.resPrime.prop hc (covers l g hg),?_⟩
    intro u hu
    obtain ⟨r,hr,hband⟩ := Set.mem_iUnion₂.mp hu
    have hr' := List.mem_toFinset.mp (Finset.mem_filter.mp hr).1
    have nonneg : 0 ≤ marker G := by unfold marker; positivity
    exact (mul_le_mul_of_nonneg_right ((top r hr').2 u hband) nonneg).trans small.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Enlarged1821
#print axioms Erdos366.Skeleton.Neutral.Step1821
#print axioms Erdos366.Skeleton.Neutral.Decodes1821
#print axioms Erdos366.Skeleton.Neutral.class_read1821
#print axioms Erdos366.Skeleton.Neutral.tuple_read1821
#print axioms Erdos366.Skeleton.Neutral.decoding1821
