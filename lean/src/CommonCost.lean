import CO11Final
import BI78Batch

namespace Erdos366.JointCost
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7500
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.BaseChange Erdos366.VectorGate Erdos366.TapPrice
open Erdos366.ReadingGate Erdos366.RestoreGate Erdos366.Projection Erdos366.DualGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
  {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
  [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]

def Seen (L : List (Request T P)) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) :=
  ∀ b ∈ L, Δ.Supplies b.probe (fun i => b.port i ∘ j i)

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem seen_append (a b : List (Request T P)) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) :
    Seen (a ++ b) Δ j ↔ Seen a Δ j ∧ Seen b Δ j := by
  simp only [Seen,List.mem_append,or_imp,forall_and]

theorem list_le (Γ : Ctx T P) (a b : List (Request T P))
    (s : ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Δ : Ctx T D) (j : ∀ i, D i → P i), Γ.Ext Δ j → Seen a Δ j → Seen b Δ j) :
    sequential b Γ (fun _ => id) ≤ sequential a Γ (fun _ => id) := by
  by_cases hb : b = []
  · subst b
    simpa only [List.nil_append] using append_lower [] a Γ (fun _ => id)
  obtain ⟨y,hy⟩ := VectorGate.collect b hb
  rw [(hy Γ (fun _ => id)).1]
  by_cases ha : a = []
  · subst a
    exact ((hy Γ (fun _ => id)).2.mpr
      (s Γ _ Γ.ext_refl (by simp [Seen]))).inc.le
  obtain ⟨x,hx⟩ := VectorGate.collect a ha
  rw [(hx Γ (fun _ => id)).1]
  have h : (Γ.att x.probe x.port).Supplies y.probe (fun i => y.port i ∘ Prod.fst) :=
    (hy _ (fun _ => Prod.fst)).2.mpr
      (s _ _ (Γ.att_ext x.probe x.port)
        ((hx _ (fun _ => Prod.fst)).2.mp (Γ.supplies_att x.probe x.port)))
  have k := Γ.inc_swap x.probe y.probe x.port y.port
  change Γ.inc x.probe x.port + (Γ.att x.probe x.port).inc y.probe
    (fun i => y.port i ∘ Prod.fst) = _ at k
  rw [h.inc,add_zero] at k
  change Γ.inc y.probe y.port ≤ Γ.inc x.probe x.port
  rw [k]
  exact le_add_of_nonneg_right ((Γ.att y.probe y.port).inc_nonneg x.probe (fun i v => x.port i v.1))

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem prefix_le (a b t : List (Request T P)) (Γ : Ctx T Q) (f : ∀ i, Q i → P i)
    (r : Asymptotic u)
    (s : ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Δ : Ctx T D) (j : ∀ i, D i → Q i), Γ.Ext Δ j →
        sequential a Δ (fun i => f i ∘ j i) ≤ sequential b Δ (fun i => f i ∘ j i) + r) :
    sequential (t ++ a) Γ f ≤ sequential (t ++ b) Γ f + r := by
  induction t generalizing Q with
  | nil => exact s Γ (fun _ => id) Γ.ext_refl
  | cons v t ih =>
    rw [List.cons_append,List.cons_append,sequential,sequential,add_assoc]
    apply add_le_add le_rfl
    apply ih
    intro D _ _ Δ j e
    exact s Δ _ ((Γ.att_ext v.probe (fun i => v.port i ∘ f i)).trans e)

variable {Λ X : Type} [AddCommGroup X] {A : Λ → Type} [∀ l, AddCommGroup (A l)]

/-- A whole finite list of literal or finite taps has the same cost and
the same supply conditions as one fixed list of finite requests. The suffix
can include both kinds of marker and a joint digit request. -/
theorem represent (J : Sector) (Γ : Ctx T P) (g : ∀ l, X →+ A l) (ok : ∀ l, Admits (A l))
    (x : ∀ i, P i → X) (d : Λ → ℝ) {h : ℝ} (hd : ∀ l, d l ≤ h) (l : List Λ) :
    ∃ q : List (Request T P),
      (∀ a : List (Request T P),
        billOf T (A := fun l _ => A l) (fun l _ => g l) d (l.map Sum.inr ++ a.map Sum.inl)
          Γ (fun _ => id) x = sequential (q ++ a) Γ (fun _ => id)) ∧
      ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
        (Δ : Ctx T D) (j : ∀ i, D i → P i), Seen q Δ j ↔
        ∀ k ∈ l, Δ.At (X := fun _ => A k) (fun _ => up (d k))
          (fun i b => g k (x i (j i b))) := by
  let c := fun k i => Classical.choice (code_exists (ok k) (g k ∘ x i))
  let w := fun k i => (c k i).e.comp (g k)
  let ticket := fun k => point (tapTest T J (w k) (hd k)) x
  refine ⟨l.map ticket,?_,?_⟩
  · intro a
    have hf : SameFibres (A := fun l _ => A l) (fun k _ => g k) w x x := by
      intro k i b b'
      exact ⟨fun eq => congrArg (c k i).e eq,(c k i).sep b b'⟩
    rw [sheet_price J d hd _ Γ _ hf]
    simp only [joint,sheet,List.map_append,List.map_map]
    change sequential (l.map ticket ++ a.map id) Γ (fun _ => id) = _
    rw [List.map_id]
  · intro D _ _ Δ j
    constructor
    · intro s k hk
      have rt := s (ticket k) (List.mem_map.mpr ⟨k,hk,rfl⟩)
      change Δ.Supplies (X := fun i => (c k i).B) (Raw.tap (fun _ => up (d k)))
        (fun i b => (c k i).e (g k (x i (j i b)))) at rt
      have r := Ctx.supplies_tap.mp rt
      apply r.of_factors
      filter_upwards with i
      intro a b eq
      exact (c k i).sep (j i a) (j i b) eq
    · intro r b hb
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
      change Δ.Supplies (X := fun i => (c k i).B) (Raw.tap (fun _ => up (d k)))
        (fun i b => (c k i).e (g k (x i (j i b))))
      exact Ctx.supplies_tap.mpr ((r k hk).map (fun i => (c k i).e))


/-- The same (possibly repeated) list of test indices is used on the two
outputs. The error only occurs in the price for appending the old markers. -/
theorem compare (J : Sector) (Γ : Ctx T P) (g : ∀ l, X →+ A l) (ok : ∀ l, Admits (A l))
    (x y : ∀ i, P i → X) (d : Λ → ℝ) {h : ℝ} (hd : ∀ l, d l ≤ h) (l : List Λ)
    (old new : List (Request T P)) (digit : Request T P) (r : Asymptotic u)
    (paid : ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Δ : Ctx T D) (j : ∀ i, D i → P i), Γ.Ext Δ j →
        sequential (new ++ old) Δ j ≤ sequential new Δ j + r)
    (recover : ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Δ : Ctx T D) (j : ∀ i, D i → P i), Γ.Ext Δ j → Seen new Δ j →
        Δ.Supplies digit.probe (fun i => digit.port i ∘ j i) ∧
        ∀ k ∈ l, Δ.At (X := fun _ => A k) (fun _ => up (d k)) (fun i b => g k (y i (j i b))) →
          Δ.At (X := fun _ => A k) (fun _ => up (d k)) (fun i b => g k (x i (j i b)))) :
    billOf T (A := fun l _ => A l) (fun l _ => g l) d
      (l.map Sum.inr ++ (old ++ [digit]).map Sum.inl) Γ (fun _ => id) x ≤
    billOf T (A := fun l _ => A l) (fun l _ => g l) d
      (l.map Sum.inr ++ new.map Sum.inl) Γ (fun _ => id) y + r := by
  obtain ⟨a,pa,sa⟩ := represent J Γ g ok x d hd l
  obtain ⟨b,pb,sb⟩ := represent J Γ g ok y d hd l
  rw [pa,pb]
  refine le_trans ?_ (prefix_le (new ++ old) new b Γ (fun _ => id) r paid)
  apply list_le
  intro D _ _ Δ j e sup
  rw [seen_append,seen_append,sb] at sup
  obtain ⟨dig,move⟩ := recover Δ j e sup.2.1
  rw [seen_append,seen_append,sa]
  refine ⟨fun k hk => move k hk (sup.1 k hk),sup.2.2,?_⟩
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  exact dig

omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem pull_seen {B : α → Type} (a : List (Request T B))
    (k : ∀ i, P i → B i) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) :
    Seen (a.map (along k)) Δ j ↔ Seen a Δ (fun i => k i ∘ j i) := by
  constructor
  · exact fun s b hb => s (along k b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
  · intro s b hb
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    exact s w hw

end
end Erdos366.JointCost

namespace Erdos366.JointCost
noncomputable section
open Erdos366.LinearGate Erdos366.ReadingGate Erdos366.BaseChange Erdos366.DualGate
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



open Erdos366.RegisterGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β] [Fintype K]
    {G : ℕ} {tag : β → Sector} {m : β → Multiplier E}
    {v₀ : FinPlace E} {ξ : ℝ} {L : ScaledModel v₀ ξ} 
    {P Q : L.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}
variable {R : List (Entry β E)} {M ε : ℝ} {c : β → ℝ}

open Erdos366.MarkerGate

/-- Common-context comparison before dropping either shadow.
The digit observation is a single tap on the entire box. -/
theorem common_cost (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))))
    {k : ∀ i, Q i → P i × Box K (batch G) (fun l => Residue (m l))}
    (ek : (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))).Ext Δ k)
    {y z : K → ∀ i, Q i → Extension (batch G) δ} {h : ℝ}
    (dec : Decodes L Γ K G tag m new R c ε)
    {n : ℕ} {A₀ : ℝ}
    (paid : Restores L Γ K G tag m old new R c ε M n A₀)
    (recover : Images L Γ Δ K G tag t m δ new k y z R c ε h)
    (height : testTop G ≤ h)
    (R₀ : K → List (Entry β E)) (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (order : List K) (all : ∀ a, a ∈ order)
    {Λ : Type} {A : Λ → Type} [∀ l, AddCommGroup (A l)] [∀ l, Module (𝓞 E) (A l)]
    (ok : ∀ l, Admits (A l)) (good : ∀ l, Allowed v₀.resPrime.val (A l))
    (φ : ∀ l, (K → Extension (batch G) δ) →ₗ[𝓞 E] A l)
    (d : Λ → ℝ) (hd : ∀ l, 0 ≤ d l ∧ d l ≤ testTop G) (l : List Λ) :
    let left := (schedule L old c ε R₀ [] order).map
      (along (fun i => (Prod.fst : P i × Box K (batch G) (fun l => Residue (m l)) → P i)))
    let right := schedule L new c ε R₀ R order
    let digit := along (fun i => Prod.snd ∘ k i)
      (observeDigits L.series K (batch G) (fun l => Residue (m l)) (marker G))
    let f := fun w (_ : L.ι) => (φ w).toAddMonoidHom
    billOf L.series (A := fun w _ => A w) f d
      (l.map Sum.inr ++ (left.map (along k) ++ [digit]).map Sum.inl)
      Δ (fun _ => id) (fun i b a => y a i b) ≤
    billOf L.series (A := fun w _ => A w) f d
      (l.map Sum.inr ++ (right.map (along k)).map Sum.inl)
      Δ (fun _ => id) (fun i b a => z a i b) +
      Asymptotic.const L.U (RestoreGate.charge v₀.resPrime.val G tag ε R₀ R order) := by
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

end
end Erdos366.JointCost
namespace Erdos366.JointCost
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7500
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.ReadingGate Erdos366.DualGate
open Erdos366.DigitPrice Erdos366.RemovalGate Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.BatchGate Erdos366.RawPacket
open Erdos366.LeafScale Erdos366.ShadowGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
  {P Q V W : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
  [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
  [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
  [∀ i, Finite (W i)] [∀ i, Nonempty (W i)]
  {Λ X : Type} [AddCommGroup X] {A : Λ → Type} [∀ l, AddCommGroup (A l)]

/- An output test followed by pulled marker requests.
The base projection can be changed on a null set of indices. -/
omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem pull_bill (J : Sector) (Γ : Ctx T W) (g : ∀ l, X →+ A l)
    (ok : ∀ l, Admits (A l)) (d : Λ → ℝ) {h : ℝ} (hd : ∀ l, d l ≤ h) (l : List Λ)
    (a : List (Request T P)) (j k : ∀ i, W i → P i) (e : ∀ᶠ i in u, j i = k i)
    (x : ∀ i, W i → X) :
    billOf T (A := fun w _ => A w) (fun w _ => g w) d (l.map Sum.inr ++ a.map Sum.inl) Γ j x =
    billOf T (A := fun w _ => A w) (fun w _ => g w) d
      (l.map Sum.inr ++ (a.map (along k)).map Sum.inl) Γ (fun _ => id) x := by
  have bi : billOf T (A := fun w _ => A w) (fun w _ => g w) d
      (l.map Sum.inr ++ a.map Sum.inl) Γ j x =
    billOf T (A := fun w _ => A w) (fun w _ => g w) d
      (l.map Sum.inr ++ (a.map (along j)).map Sum.inl) Γ (fun _ => id) x := by
    induction l generalizing Γ with
    | cons w l ih =>
      rw [List.map_cons,List.map_cons,List.cons_append,List.cons_append,billOf,billOf]
      exact congrArg (_ + ·) (ih _)
    | nil =>
      simp only [List.map_nil,List.nil_append]
      suffices ∀ {B : α → Type} [∀ i, Finite (B i)] [∀ i, Nonempty (B i)]
        (b : List (Request T P)) (Δ : Ctx T B) (f : ∀ i, B i → W i) (y : ∀ i, B i → X),
          billOf T (A := fun w _ => A w) (fun w _ => g w) d (b.map Sum.inl)
            Δ (fun i => j i ∘ f i) y =
          billOf T (A := fun w _ => A w) (fun w _ => g w) d ((b.map (along j)).map Sum.inl)
            Δ f y from this a Γ (fun _ => id) x
      intro B _ _ b
      induction b generalizing B with
      | nil => intros; rfl
      | cons w b ih =>
        intro Δ f y
        rw [List.map_cons,List.map_cons,List.map_cons,billOf,billOf]
        exact congrArg (_ + ·) (ih _ (fun i => f i ∘ Prod.fst) (fun i => y i ∘ Prod.fst))
  obtain ⟨q,tq,_⟩ := represent J Γ g ok x d hd l
  rw [bi,tq,tq]
  have mono (f f' : ∀ i, W i → P i) (ef : ∀ᶠ i in u, f i = f' i) :
      sequential (q ++ a.map (along f')) Γ (fun _ => id) ≤
      sequential (q ++ a.map (along f)) Γ (fun _ => id) := by
    apply list_le
    intro D _ _ Δ v _ sup
    rw [seen_append,pull_seen] at sup ⊢
    refine ⟨sup.1,?_⟩
    intro z hz
    refine (sup.2 z hz).congr ?_
    filter_upwards [ef] with i hi
    rw [hi]
  exact le_antisymm (mono k j (e.mono fun _ h => h.symm)) (mono j k e)

/-- Each removal error is a single rate for the entire list. -/
theorem two_removals {K β : Type} [Fintype K] [Fintype β] {G : ℕ} {t : Tree β Unit}
    {C : ℝ} {tag : β → Sector} {R : β → Type} [∀ l, Fintype (R l)] [∀ l, AddCommGroup (R l)]
    {Δ : Ctx T Q} {Ξ : Ctx T V} {Ω : Ctx T W}
    {r : ∀ i, W i → Q i × Box K (batch G) R} {v : ∀ i, W i → V i}
    (acc : Account K t G 1 C tag R Δ Ω r) (ch : Charges K t G 1 C Ξ Ω v)
    (g : ∀ l, X →+ A l) (ok : ∀ l, Admits (A l)) (d : Λ → ℝ) {h : ℝ} (hd : ∀ l, d l ≤ h)
    (x : ∀ i, Q i → X) (y : ∀ i, V i → X)
    (a : List (Request T Q ⊕ Λ)) (b : List (Request T V ⊕ Λ)) (m : ℝ) (hm : 0 ≤ m)
    (err : Asymptotic u) :
    let g' := fun l (_ : α) => g l
    let price := billOf T (A := fun w _ => A w) g' d
      (withRight a (observeDigits T K (batch G) R m)) Ω r (fun i => x i ∘ Prod.fst ∘ r i)
    let price' := billOf T (A := fun w _ => A w) g' d b Ω v (fun i => y i ∘ v i)
    price ≤ price' + err →
    billOf T (A := fun w _ => A w) g' d a Δ (fun _ => id) x +
      Asymptotic.const u (digitAmount K (batch G) tag R m) ≤
    billOf T (A := fun w _ => A w) g' d b Ξ (fun _ => id) y + err +
      Asymptotic.const u ((Fintype.card K : ℝ) * 1 * (batch G : ℝ) * (rootSector t).mass *
        (G:ℝ)^(-C)) + Asymptotic.const u ((Fintype.card K : ℝ) * 1 * (batch G : ℝ) *
        (rootSector t).mass * (G:ℝ)^(-C)) := by
  intro g' price price' bound
  have ho := ((acc m hm g' d a x).2 (fun k _ => ok k) h hd).1
  have hn := (ch.2.2 g' (fun k _ => ok k) y d hd b).1
  have lo := (abs_le.mp ho).1
  have hi := (abs_le.mp hn).2
  have hneg := neg_le.mp lo
  rw [neg_sub] at hneg
  have ho' := sub_le_iff_le_add'.mp hneg
  have hn' := sub_le_iff_le_add'.mp hi
  exact ho'.trans ((add_le_add (bound.trans (add_le_add hn' le_rfl)) le_rfl).trans_eq
    (by ac_rfl))

end
end Erdos366.JointCost

namespace Erdos366.JointCost
noncomputable section
open Erdos366.LinearGate Erdos366.ReadingGate Erdos366.BaseChange Erdos366.DualGate
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 1250000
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
variable {E : Type} [Field E] [NumberField E] {β K : Type} [Fintype β] [Fintype K]
    {G : ℕ} {tag : β → Sector} {m : β → Multiplier E}
    {v₀ : FinPlace E} {ξ : ℝ} {L : ScaledModel v₀ ξ} 
    {P Q : L.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx L.series P} {Δ : Ctx L.series Q}
    {δ : 𝓞 E} {I : Sector} {t : Tree β Unit}
variable {R : List (Entry β E)} {M ε : ℝ} {c : β → ℝ}

open Erdos366.MarkerGate

/-- Positive scale, original separate backgrounds. Both removal costs and
the old-marker restoration charge appear explicitly. -/
theorem separate_cost (old : K → LeafData E G tag Γ)
    (new : K → LeafData E G tag (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))))
    {U V : L.ι → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    {Θ : Ctx L.series U} {Ξ : Ctx L.series V}
    {j : ∀ i, U i → P i} {b : ∀ i, V i → P i × Box K (batch G) (fun l => Residue (m l))}
    {r : ∀ i, Q i → U i × Box K (batch G) (fun l => Residue (m l))}
    {v : ∀ i, Q i → V i} {C : ℝ}
    (acc : Account K t G 1 C tag (fun l => Residue (m l)) Θ Δ r)
    (ch : Charges K t G 1 C Ξ Δ v)
    (sq : ∀ᶠ i in L.U, Prod.map (j i) id ∘ r i = b i ∘ v i)
    (ek : (Γ.prod (zeroDigits L.series K (batch G) tag
      (fun l => Residue (m l)))).Ext Δ (fun i => b i ∘ v i))
    {y : K → ∀ i, U i → Extension (batch G) δ}
    {z : K → ∀ i, V i → Extension (batch G) δ} {h : ℝ}
    (dec : Decodes L Γ K G tag m new R c ε)
    {n : ℕ} {A₀ : ℝ}
    (paid : Restores L Γ K G tag m old new R c ε M n A₀)
    (recover : Images L Γ Δ K G tag t m δ new (fun i => b i ∘ v i)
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
      Asymptotic.const L.U (digitAmount K (batch G) tag (fun l => Residue (m l)) (marker G)) ≤
    billOf L.series (A := fun w _ => A w) f d (l.map Sum.inr ++ right.map Sum.inl)
      Ξ (fun _ => id) (fun i w a => z a i w) +
      Asymptotic.const L.U (RestoreGate.charge v₀.resPrime.val G tag ε R₀ R order) + err + err := by
  intro left right f err
  let g := fun w => (φ w).toAddMonoidHom
  let x := fun i w a => y a i w
  let z' := fun i w a => z a i w
  let Y := fun i => x i ∘ Prod.fst ∘ r i
  let Z := fun i => z' i ∘ v i
  let cost := Asymptotic.const L.U (RestoreGate.charge v₀.resPrime.val G tag ε R₀ R order)
  have short := fun w => (hd w).2
  refine two_removals acc ch g ok d short x z' (l.map Sum.inr ++ left.map Sum.inl)
    (l.map Sum.inr ++ right.map Sum.inl) (marker G) ?_ cost ?_
  · unfold marker
    positivity
  let digit := observeDigits L.series K (batch G) (fun l => Residue (m l)) (marker G)
  let suffix := (left.map (along (fun i =>
      (Prod.fst : U i × Box K (batch G) (fun l => Residue (m l)) → U i)))) ++
    [along (fun _ => Prod.snd) digit]
  let small := ((schedule L old c ε R₀ [] order).map (along (fun i =>
      (Prod.fst : P i × Box K (batch G) (fun l => Residue (m l)) → P i)))) ++
    [along (fun _ => Prod.snd) digit]
  let J := fun i => Prod.map (j i) (@id (Box K (batch G) (fun l => Residue (m l))))
  let k := fun i => b i ∘ v i
  have h₀ : withRight (l.map Sum.inr ++ left.map Sum.inl) digit =
      l.map Sum.inr ++ suffix.map Sum.inl := by
    simp only [withRight,suffix,List.map_append,List.map_map,List.map_cons,
      List.map_nil,List.append_assoc]
    rfl
  have h₁ : suffix.map (along r) = small.map (along (fun i => J i ∘ r i)) := by
    simp only [suffix,small,left,List.map_append,List.map_map,List.map_cons,List.map_nil]
    rfl
  have target := common_cost old new ek dec paid recover height R₀ sep order all ok good φ d hd l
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
end Erdos366.JointCost
namespace Erdos366.JointCost
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6200
open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate
open Erdos366.RegisterGate Erdos366.LeafScale Erdos366.ShadowGate
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
  {K β : Type} [Fintype K] [Fintype β] {G : ℕ}
  {R : List (Entry β E)} {M ε : ℝ} {c : β → ℝ} {m : β → Multiplier E}

def nominal (R : List (Entry β E)) (l : β) (g : Gal(E/ℚ)) :=
  (R.map fun r => if r.leaf = l ∧ r.aut = g then Real.log (r.hi / r.lo) else 0).sum

/-- Count repetitions in both the widths and the enlargement. The set of
automorphisms may have far fewer elements than the list of markers. -/
theorem grouped (tag : β → Sector) (b : ℕ) (ε : ℝ) (S : β → Finset Gal(E/ℚ))
    (top : ∀ r ∈ R, r.height = marker G)
    (sub : ∀ r ∈ R, r.aut ∈ S r.leaf) :
    capacity b tag ε R =
      b * marker G * ((∑ l, (tag l).mass * ∑ g ∈ S l, nominal R l g)
        + 2*ε * (R.map (fun r => (tag r.leaf).mass)).sum) := by
  induction R with
  | nil => simp [capacity,nominal]
  | cons r R ih =>
    have hr := sub r (List.mem_cons_self ..)
    have eq : (∑ l, (tag l).mass * ∑ g ∈ S l,
        (if r.leaf = l ∧ r.aut = g then Real.log (r.hi/r.lo) else 0)) =
        (tag r.leaf).mass * Real.log (r.hi/r.lo) := by
      rw [Finset.sum_eq_single r.leaf]
      · simp [hr]
      · intro l _ ne
        simp [Ne.symm ne]
      · simp
    have t := ih (fun a ha => top a (List.mem_cons_of_mem _ ha))
      (fun a ha => sub a (List.mem_cons_of_mem _ ha))
    have add (l : β) (g : Gal(E/ℚ)) :
        nominal (r::R) l g =
        (if r.leaf = l ∧ r.aut = g then Real.log (r.hi/r.lo) else 0) + nominal R l g := rfl
    change (b:ℝ)*scalarCost tag ε r + capacity b tag ε R = _
    rw [t]
    simp only [add,Finset.sum_add_distrib,mul_add,List.map_cons,List.sum_cons]
    rw [eq,scalarCost,top r (List.mem_cons_self ..)]
    ring

/-- One-sided condition (i) suffices. The exact price of all digits is
subtracted before charging the nominal errors and the band enlargement. -/
theorem capacities (K : Type) [Fintype K] (tag : β → Sector) (R₀ : K → List (Entry β E))
    (step : Step v κ G R c ε M m) (top : ∀ r ∈ R, r.height = marker G)
    (η : ℝ) (period : ∀ l, ∀ g ∈ used R l,
      nominal R l g ≤ Real.log v.resPrime.val + η) :
    (∑ a, capacity (batch G) tag ε (R₀ a ++ R)) - (∑ a, capacity (batch G) tag ε (R₀ a)) ≤
    digitAmount K (batch G) tag (fun l => Residue (m l)) (marker G) +
      (Fintype.card K : ℝ) * batch G * marker G *
        ((∑ l, (tag l).mass * ((used R l).card * η)) +
          2*ε * (R.map fun r => (tag r.leaf).mass).sum) := by
  have sub : ∀ r ∈ R, r.aut ∈ used R r.leaf := by
    intro r hr
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,rfl⟩,rfl⟩
  have add (a : K) : capacity (batch G) tag ε (R₀ a ++ R) =
      capacity (batch G) tag ε (R₀ a) + capacity (batch G) tag ε R := by
    simp only [capacity,List.map_append,List.sum_append]
  have sum : (∑ l, (tag l).mass * ∑ g ∈ used R l, nominal R l g) ≤
      (∑ l, (tag l).mass * Real.log (Fintype.card (Residue (m l)))) +
      (∑ l, (tag l).mass * ((used R l).card * η)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_add,split_card step.1 (step.2.2.2.2.2.1 l),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (tag l).mass_pos.le
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := used R l) (fun g hg => period l g hg))
  simp only [add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    add_sub_cancel_left]
  rw [grouped tag (batch G) ε (used R) top sub]
  unfold digitAmount
  have h := mul_le_mul_of_nonneg_left sum
    (show 0 ≤ (Fintype.card K:ℝ) * batch G * marker G by unfold marker; positivity)
  linarith only [h]

open Erdos366.RestoreGate
/-- The number of distinct automorphisms used at a leaf is bounded by
the number of occurrences there, including repeated entries. -/
theorem distinct_le (tag : β → Sector) (R : List (Entry β E)) :
    (∑ l, (tag l).mass * ((used R l).card : ℝ)) ≤
    (R.map fun r => (tag r.leaf).mass).sum := by
  induction R with
  | nil => simp [used]
  | cons r R ih =>
    have delta (l : β) : (tag l).mass * ((used (r::R) l).card:ℝ) ≤
        (if r.leaf = l then (tag r.leaf).mass else 0) + (tag l).mass * ((used R l).card:ℝ) := by
      by_cases e : r.leaf = l
      · subst l
        have eq : used (r::R) r.leaf = insert r.aut (used R r.leaf) := by
          simp [used,Finset.filter_insert]
        rw [ite_eq_left rfl,eq]
        have el : ((insert r.aut (used R r.leaf)).card : ℝ) ≤
            (used R r.leaf).card + (1:ℝ) := by exact_mod_cast Finset.card_insert_le r.aut (used R r.leaf)
        simpa only [mul_add,mul_one,add_comm] using
          mul_le_mul_of_nonneg_left el (tag r.leaf).mass_pos.le
      · have eq : used (r::R) l = used R l := by simp [used,Finset.filter_insert,e]
        rw [eq,ite_eq_right e,zero_add]
    refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun l _ => delta l)) ?_
    rw [Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    simpa using add_le_add (le_refl (tag r.leaf).mass) ih

/-- One packet count and one relative mass bound for all newly added
markers. No count of output tests enters the estimate. -/
theorem capacity_error (K : Type) [Fintype K] (tag : β → Sector) (R₀ : K → List (Entry β E))
    (step : Step v κ G R c ε M m) (top : ∀ r ∈ R, r.height = marker G)
    {η ω B : ℝ} (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hb : 0 ≤ B)
    (num : (R.length:ℝ) ≤ B*G) (wt : ∀ r ∈ R, (tag r.leaf).mass ≤ ω*B)
    (period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v.resPrime.val + η) :
    (∑ a, capacity (batch G) tag ε (R₀ a ++ R)) - (∑ a, capacity (batch G) tag ε (R₀ a)) ≤
    digitAmount K (batch G) tag (fun l => Residue (m l)) (marker G) +
      ((Fintype.card K : ℝ) * batch G * ω) * (B^2 * G * marker G * (η+2*ε)) := by
  have co := capacities K tag R₀ step top η period
  have agg := (by_length (fun r : Entry β E => (tag r.leaf).mass) R _ wt).trans
    (mul_le_mul_of_nonneg_right num (mul_nonneg hw.le hb))
  have first := mul_le_mul_of_nonneg_right ((distinct_le tag R).trans agg) hn
  rw [Finset.sum_mul] at first
  simp only [mul_assoc] at first
  have second := mul_le_mul_of_nonneg_left agg (show 0 ≤ 2*ε by positivity)
  refine co.trans (add_le_add le_rfl ?_)
  have hh := mul_le_mul_of_nonneg_left (add_le_add first second)
    (show 0 ≤ (Fintype.card K:ℝ) * batch G * marker G by unfold marker; positivity)
  simp only [mul_assoc] at hh ⊢
  exact hh.trans_eq (by ring)

/-- Apply the separately checked price comparison once its two endpoint
costs are real. This is the normalized inequality before taking any means. -/
theorem net {α : Type} {u : Ultrafilter α}
    (tag : β → Sector) (R₀ : K → List (Entry β E)) (order : List K)
    (size : order.length = Fintype.card K)
    (step : Step v κ G R c ε M m) (top : ∀ r ∈ R, r.height = marker G)
    {η ω B C : ℝ} {n : ℕ} (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hb : 0 ≤ B)
    (num : (R.length:ℝ) ≤ B*G) (wt : ∀ r ∈ R, (tag r.leaf).mass ≤ ω*B)
    (period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v.resPrime.val + η)
    (growth : Growth n G v.resPrime.val ω tag ε R₀)
    {old new : Asymptotic u} {w w' : ℝ}
    (rep : old = Asymptotic.const u w) (rep' : new = Asymptotic.const u w')
    (pos : 0 < (Fintype.card K : ℝ) * batch G * ω) :
    let err := Asymptotic.const u ((Fintype.card K : ℝ) * 1 * (batch G:ℝ) * ω * (G:ℝ)^(-C))
    let unit := (Fintype.card K : ℝ) * batch G * ω
    old + Asymptotic.const u (digitAmount K (batch G) tag (fun l => Residue (m l)) (marker G)) ≤
      new + Asymptotic.const u (RestoreGate.charge v.resPrime.val G tag ε R₀ R order) + err + err →
    (w - ∑ a, capacity (batch G) tag ε (R₀ a)) / unit ≤
    (w' - ∑ a, capacity (batch G) tag ε (R₀ a ++ R)) / unit +
      ((G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2) + 2*(G:ℝ)^(-C) + B^2 * G * marker G * (η+2*ε)) := by
  intro err base compare
  have cap := capacity_error K tag R₀ step top he hn hw hb num wt period
  have rest := charge_le v.resPrime.property hw he growth R order
  rw [size] at rest
  unfold err at compare
  rw [rep,rep',← map_add,← map_add,← map_add,← map_add,Asymptotic.const_le] at compare
  rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  linarith only [cap,rest,compare]

end
end Erdos366.JointCost
