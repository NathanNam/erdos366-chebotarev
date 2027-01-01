import CM11Chinese
import CM11Residues
namespace Erdos366.SplitDigits
noncomputable section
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
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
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

/-- Convert a complete set of label taps to a single digit. -/
theorem class_tap (sp : Split E p) {s : Finset Gal(E/ℚ)}
    {m : Multiplier E} (gen : Generates (over v) s m)
    {d : ℕ} (L : Set (Fin d → 𝓞 E))
    (x : ∀ i, Q i → ↥L × (Fin d → Residue m)) (k : Fin d)
    (obs : ∀ g ∈ s, Δ.At (X := fun _ => ZMod p) (fun _ => up t)
      (fun i w => coord sp (over v) g (affine m L (x i w) k))) :
    Δ.At (X := fun _ => Residue m) (fun _ => up t) (fun i w => (x i w).2 k) := by
  have all := (Ctx.at_pi (Γ := Δ) (s := fun _ => up t) (X := fun (_ : ↥s) _ => ZMod p)
    (x := fun i w g => coord sp (over v) g.val (affine m L (x i w) k))).mpr
    (fun g => obs _ g.property)
  exact (all.map (Y := fun _ => Residue m) (fun _ => (crt sp gen).symm)).congr
    (.of_forall fun i => funext fun w => decode sp gen L (x i w) k)

/-- Each packet reads the same extra register. The old lists can differ. -/
theorem tuple_tap (sp : Split E p) (hk : 0 ≤ κ)
    (hc : ∀ l, 0 < c l) {s : β → Finset Gal(E/ℚ)}
    {m : β → Multiplier E} (gen : ∀ l, Generates (over v) (s l) (m l))
    (cv : ∀ l, ∀ g ∈ s l, Covered p κ t R c ε l g)
    (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag
      (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))))
    (ex : ∀ a, Expanded m a (old a) (new a))
    {j : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))}
    (ext : (Γ.prod (zeroDigits Z.series K (batch G) tag (fun l => Residue (m l)))).Ext Δ j)
    (h : ∀ a, Loaded Z (incl v) (new a).L tag c ε R Δ (fun i => (new a).f i ∘ j i)) :
    let b := observeDigits Z.series K (batch G) (fun l => Residue (m l)) t
    Δ.Supplies b.probe (fun i => b.port i ∘ Prod.snd ∘ j i) := by
  intro b
  apply Ctx.supplies_tap.mpr
  refine (Ctx.at_pi (X := fun (_ : K) _ => ∀ l, Fin (batch G) → Residue (m l))
    (x := fun i w => (j i w).2)).mpr fun a => ?_
  refine (Ctx.at_pi (X := fun l _ => Fin (batch G) → Residue (m l))
    (x := fun i w => (j i w).2 a)).mpr fun l => ?_
  refine (Ctx.at_pi (X := fun (_ : Fin (batch G)) _ => Residue (m l))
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
  refine class_tap sp (gen l) ((old a).L l)
    (fun i w => ((old a).f i (j i w).1 l,(j i w).2 a l)) k ?_
  intro g hg
  have tap := residue_tap sp hk hc (h a) l g k (cv l g hg) letter.1 letter.2
  apply tap.congr
  exact .of_forall fun i => funext fun w =>
    congrArg (coord sp (over v) g) ((ex a).2.2 i (j i w) l k)

end
end Erdos366.SplitDigits
