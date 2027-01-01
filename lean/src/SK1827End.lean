import SK1825End
import SK1826End
import CP11Point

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


open Erdos366.LinearGate Erdos366.ReadingGate Erdos366.BaseChange Erdos366.DualGate
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate
omit [IsGalois ℚ E]
set_option maxHeartbeats 4200000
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



open Erdos366.RegisterGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.MarkerGate Erdos366.JointCost
open Erdos366.ReturnGate Erdos366.JointCost Erdos366.SplitDigits
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β] [Fintype K]
    {G : ℕ} {tag : β → Sector} {m : β → Section1817 E}
    {v₀ : FinPlace E} {ξ : ℝ} {L : ScaledModel v₀ ξ} 
    {P Q : L.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}
variable {R : List (Entry β E)} {M ε : ℝ} {c : β → ℝ}

theorem common_cost1827 (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => (m l).A))))
    {k : ∀ i, Q i → P i × Box K (batch G) (fun l => (m l).A)}
    (ek : (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => (m l).A))).Ext Δ k)
    {y z : K → ∀ i, Q i → Extension (batch G) δ} {h : ℝ}
    (dec : Decodes1821 L Γ K G tag m new R c ε)
    {n : ℕ} {A₀ : ℝ}
    (paid : restores1825 L Γ K G tag m old new R c ε M n A₀)
    (recover : Images1826 L Γ Δ K G tag t m δ new k y z R c ε h)
    (height : testTop G ≤ h)
    (R₀ : K → List (Entry β E)) (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (order : List K) (all : ∀ a, a ∈ order)
    {Λ : Type} {A : Λ → Type} [∀ l, AddCommGroup (A l)] [∀ l, Module (𝓞 E) (A l)]
    (ok : ∀ l, Admits (A l)) (good : ∀ l, Allowed v₀.resPrime.val (A l))
    (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] A l)
    (d : Λ → ℝ) (hd : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ) :
    let left := (schedule L old c ε R₀ [] order).map
      (along (fun i => (Prod.fst : P i × Box K (batch G) (fun l => (m l).A) → P i)))
    let right := schedule L new c ε R₀ R order
    let digit := along (fun i => Prod.snd ∘ k i)
      (observeDigits L.series K (batch G) (fun l => (m l).A) (marker G))
    let f := fun w (_ : L.ι) => (φ w).toAddMonoidHom
    billOf L.series (A := fun w _ => A w) f d
      (l.map Sum.inr ++ (left.map (along k) ++ [digit]).map Sum.inl)
      Δ (fun _ => id) (fun i b a => y a i b) ≤
    billOf L.series (A := fun w _ => A w) f d
      (l.map Sum.inr ++ (right.map (along k)).map Sum.inl)
      Δ (fun _ => id) (fun i b a => z a i b) +
      Asymptotic.const L.U (RestoreGate.charge v₀.resPrime.val G tag ε R₀ (order.flatMap R₀) order) := by
  intro left right digit f
  apply Erdos366.JointCost.compare (rootSector t) Δ (fun w => (φ w).toAddMonoidHom)
    ok (fun i b a => y a i b) (fun i b a => z a i b) d (fun w => (hd w).2)
    l (left.map (along k)) (right.map (along k)) digit
  · intro D _ _ Ω j e
    rw [← List.map_append, read_along, read_along]
    have r := paid Ω _ (ek.trans e) R₀ sep order all right (fun _ h₁ => h₁) order
    exact sub_le_iff_le_add'.mp r.2.1
  · intro D _ _ Ω j e sup
    have load := (pull_seen right k Ω j).mp sup
    have ld := queue_loaded (Z := L) (Δ := Ω) (R := R) (c := c) (ε := ε)
      new R₀ order all (fun i => k i ∘ j i) load
    refine ⟨dec Ω _ (ek.trans e) R₀ ld,?_⟩
    intro w _ tap
    have r := recover Ω j e R₀ order all load (testTop G) (test_nonneg G) le_rfl height
    exact r.2 _ (good w) (φ w) (d w) (hd w).1 (hd w).2 tap

theorem separate_cost1827 (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => (m l).A))))
    {U V : L.ι → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    {Θ : Ctx L.series U} {Ξ : Ctx L.series V}
    {j : ∀ i, U i → P i} {b : ∀ i, V i → P i × Box K (batch G) (fun l => (m l).A)}
    {r : ∀ i, Q i → U i × Box K (batch G) (fun l => (m l).A)}
    {v : ∀ i, Q i → V i} {C : ℝ}
    (acc : Account K t G 1 C tag (fun l => (m l).A) Θ Δ r)
    (ch : Charges K t G 1 C Ξ Δ v)
    (sq : ∀ᶠ i in L.U, Prod.map (j i) id ∘ r i = b i ∘ v i)
    (ek : (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => (m l).A))).Ext Δ (fun i => b i ∘ v i))
    {y : K → ∀ i, U i → Extension (batch G) δ}
    {z : K → ∀ i, V i → Extension (batch G) δ} {h : ℝ}
    (dec : Decodes1821 L Γ K G tag m new R c ε)
    {n : ℕ} {A₀ : ℝ}
    (paid : restores1825 L Γ K G tag m old new R c ε M n A₀)
    (recover : Images1826 L Γ Δ K G tag t m δ new (fun i => b i ∘ v i)
      (fun a i => y a i ∘ Prod.fst ∘ r i) (fun a i => z a i ∘ v i) R c ε h)
    (height : testTop G ≤ h)
    (R₀ : K → List (Entry β E)) (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (order : List K) (all : ∀ a, a ∈ order)
    {Λ : Type} {A : Λ → Type} [∀ l, AddCommGroup (A l)] [∀ l, Module (𝓞 E) (A l)]
    (ok : ∀ l, Admits (A l)) (good : ∀ l, Allowed v₀.resPrime.val (A l))
    (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] A l)
    (d : Λ → ℝ) (hd : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ) :
    let left := (schedule L old c ε R₀ [] order).map (along j)
    let right := (schedule L new c ε R₀ R order).map (along b)
    let f := fun w (_ : L.ι) => (φ w).toAddMonoidHom
    let err := Asymptotic.const L.U
      ((Fintype.card K : ℝ) * 1 * (batch G : ℝ) * (rootSector t).mass * (G:ℝ)^(-C))
    billOf L.series (A := fun w _ => A w) f d (l.map Sum.inr ++ left.map Sum.inl)
      Θ (fun _ => id) (fun i w a => y a i w) +
      Asymptotic.const L.U (digitAmount K (batch G) tag (fun l => (m l).A) (marker G)) ≤
    billOf L.series (A := fun w _ => A w) f d (l.map Sum.inr ++ right.map Sum.inl)
      Ξ (fun _ => id) (fun i w a => z a i w) +
      Asymptotic.const L.U (RestoreGate.charge v₀.resPrime.val G tag ε R₀ (order.flatMap R₀) order) + err + err := by
  intro left right f err
  let g := fun w => (φ w).toAddMonoidHom
  let x := fun i w a => y a i w
  let z' := fun i w a => z a i w
  let Y := fun i => x i ∘ Prod.fst ∘ r i
  let Z := fun i => z' i ∘ v i
  let cost := Asymptotic.const L.U (RestoreGate.charge v₀.resPrime.val G tag ε R₀ (order.flatMap R₀) order)
  have short := fun w => (hd w).2
  refine two_removals acc ch g ok d short x z' (l.map Sum.inr ++ left.map Sum.inl)
    (l.map Sum.inr ++ right.map Sum.inl) (marker G) ?_ cost ?_
  · unfold marker
    positivity
  let digit := observeDigits L.series K (batch G) (fun l => (m l).A) (marker G)
  let suffix := (left.map (along (fun i =>
      (Prod.fst : U i × Box K (batch G) (fun l => (m l).A) → U i)))) ++
    [along (fun _ => Prod.snd) digit]
  let small := ((schedule L old c ε R₀ [] order).map (along (fun i =>
      (Prod.fst : P i × Box K (batch G) (fun l => (m l).A) → P i)))) ++
    [along (fun _ => Prod.snd) digit]
  let J := fun i => Prod.map (j i) (@id (Box K (batch G) (fun l => (m l).A)))
  let k := fun i => b i ∘ v i
  have h₀ : withRight (l.map Sum.inr ++ left.map Sum.inl) digit =
      l.map Sum.inr ++ suffix.map Sum.inl := by
    simp only [withRight,suffix,List.map_append,List.map_map,List.map_cons,
      List.map_nil,List.append_assoc]
    rfl
  have h₁ : suffix.map (along r) = small.map (along (fun i => J i ∘ r i)) := by
    simp only [suffix,small,left,List.map_append,List.map_map,List.map_cons,List.map_nil]
    rfl
  have target := common_cost1827 old new ek dec paid recover height R₀ sep order all ok good φ d hd l
  rw [h₀, pull_bill (rootSector t) Δ g ok d short l suffix r r (.of_forall fun _ => rfl) Y,
      pull_bill (rootSector t) Δ g ok d short l right v v (.of_forall fun _ => rfl) Z, h₁]
  have h₂ := pull_bill (rootSector t) Δ g ok d short l small (fun i => J i ∘ r i) k sq Y
  have h₃ := pull_bill (rootSector t) Δ g ok d short l small (fun i => J i ∘ r i)
    (fun i => J i ∘ r i) (.of_forall fun _ => rfl) Y
  rw [← h₃,h₂]
  simp only [small,right,List.map_append,List.map_cons,List.map_nil,List.map_map]
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map] at target
  exact target

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common_cost1827
#print axioms Erdos366.Skeleton.Neutral.separate_cost1827
