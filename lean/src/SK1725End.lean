import SK1724End
import SK1708End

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


open Erdos366.Raise Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.BatchGate Erdos366.RingGate
open scoped NumberField BigOperators
set_option maxHeartbeats 990000
set_option maxRecDepth 17500
variable {V U T : Type} [Finite V] [Nonempty V] [Finite U] [Nonempty U] [Finite T] [Nonempty T]
  {D : Env T} {A : Env V} {B : Env U} {σ : T → V × U}
  {v : FinPlace E} {κ a H h w : ℝ} (Z : ScaledModel v κ) {I : Sector}
  (F R : Read Z.series (fun _ => D))

omit [IsGalois ℚ E] in
theorem residue1725 {C : Type} [Finite C] [AddCommGroup C]
    (hs : D.Local (A.prod B) σ) (hh : 0 ≤ h) (hw : h ≤ w) (hH : w ≤ H)
    (x₁ : V → C) (x₂ : U → C) (x : T → C)
    (t₁ : A.Typed I x₁) (t₂ : B.Typed I x₂)
    (hx : ∀ y, x y = x₁ (σ y).1 + x₂ (σ y).2)
    (hf : Read.tap (up (a+w)) (fun _ => x) ≤ F)
    (hr : Read.tap (up (a+(H-h))) (fun _ => x) ≤ R) :
    Nonempty (Attachment1724 D A B σ F R
      (Read.tap (up (a+H/2+(w-h)/2)) (fun _ => x₂))) := by
  have ty : (A.prod B).Typed I (fun z => x₁ z.1 + x₂ z.2) :=
    fun _ _ e => congrArg₂ (· + ·) (t₁ e.1) (t₂ e.2)
  rw [show x = fun y => x₁ (σ y).1 + x₂ (σ y).2 from funext hx] at hf hr
  have hi := residue1704 (A:=fun _ => A.prod B) (B:=fun _ => D)
    (e:=fun _ => σ) (Y:=fun _ => C) Z (.of_forall fun _ => hs) a hh hw hH
    (z:=fun _ z => x₁ z.1 + x₂ z.2) (.of_forall fun _ => ty)
  refine ⟨{ C := C, I := I, probe := Probe.tap (up (a+H/2+(w-h)/2)),
            left := x₁, right := x₂, tl := t₁, tr := t₂,
            eq := ?_, mid := hi.mono hf hr le_rfl }⟩
  exact Probe.read_tap (.of_forall fun _ => t₂) _

theorem jet1725 (g : Gal(E/ℚ)) (W : Band) {q N r s : ℕ}
    (hs : D.Local (A.prod B) σ) (hh : 0 ≤ h) (hw : h ≤ w) (hH : w ≤ H)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hrr : r < s) (he : W.hi*(a+H) ≤ Erdos366.Rho.top v.resPrime N r s)
    (x₁ : V → ModO E (v.resPrime.val^r)) (x₂ : U → ModO E (v.resPrime.val^r))
    (x : T → ModO E (v.resPrime.val^r))
    (t₁ : A.Typed I x₁) (t₂ : B.Typed I x₂)
    (hx : ∀ y, x y = x₁ (σ y).1 + x₂ (σ y).2)
    (hf : (arithmetic Z I (incl v) g 0 q r s (W.up 0 (a+w))).read (fun _ => x) ≤ F)
    (hb : (arithmetic Z I (incl v) g 0 q r s (W.up 0 (a+(H-h)))).read (fun _ => x) ≤ R) :
    Nonempty (Attachment1724 D A B σ F R
      ((arithmetic Z I (incl v) g 0 q r s (W.up 0 (a+H/2+(w-h)/2))).read (fun _ => x₂))) := by
  have ty : (A.prod B).Typed I (fun z => x₁ z.1 + x₂ z.2) :=
    fun _ _ e => congrArg₂ (· + ·) (t₁ e.1) (t₂ e.2)
  rw [show x = fun y => x₁ (σ y).1 + x₂ (σ y).2 from funext hx] at hf hb
  have hi := jet1704 (A:=fun _ => A.prod B) (B:=fun _ => D)
    (e:=fun _ => σ) Z (.of_forall fun _ => hs) a (incl v) g (le_refl I) 0
    hκ hrr hn (by omega : 0 < r) hr W.isBand hh hw hH
    (lowProfile211 W.pos (add_nonneg ha (hh.trans (hw.trans hH))) he)
    (z:=fun _ z => x₁ z.1 + x₂ z.2) (.of_forall fun _ => ty)
  simp only [Probe.focus_self] at hi
  exact ⟨{ C := ModO E (v.resPrime.val^r), I := I,
           probe := arithmetic Z I (incl v) g 0 q r s (W.up 0 (a+H/2+(w-h)/2)),
           left := x₁, right := x₂, tl := t₁, tr := t₂,
           eq := rfl, mid := hi.mono hf hb le_rfl }⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residue1725
#print axioms Erdos366.Skeleton.Neutral.jet1725
