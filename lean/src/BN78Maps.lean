import BE78List
import BE78Joint

namespace Erdos366.AgreeGate
open Erdos366.ForestGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α β δ V : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B C J : Sector} {v : V} {d : β → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : β → ℝ} {tag : β → Sector} {l r : Tree β δ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {z : ∀ i, P i → R i} {w : ℕ → ∀ i, P i → F i}
variable {G N : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (N i)] [∀ i, AddCommGroup (N i)]
    {m : δ → ∀ i, G i →+ G i →+ G i} {m' : δ → ∀ i, N i →+ N i →+ N i}
    {x : β → Signal P G} {x' : β → Signal P N}
    {a : Signal P G} {a' : Signal P N}

def gate (m : ∀ i, G i →+ G i →+ G i) (a b : Signal P G) : Signal P G :=
  fun i p => m i (a i p) (b i p)

def Spine (Γ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (x : β → Signal P G) : Tree β δ → Signal P G → Prop
  | .leaf _ b, a => a = x b
  | .node J g l r, a => ∃ u v, Spine Γ I m x l u ∧ Spine Γ I m x r v ∧
      Follows Γ I J (gate (m g) u v) a

theorem spine_pull (h : Spine Γ I m x r a) (e : Γ.Ext Δ j) :
    Spine Δ I m (pull x j) r (fun i => a i ∘ j i) := by
  induction r generalizing a with
  | leaf B b =>
    change a = x b at h
    subst a
    rfl
  | node J g l r il ir =>
    obtain ⟨u,v,p,q,h⟩ := h
    exact ⟨_,_,il p,ir q,follows_pull h e⟩

theorem spine_stable (hz : Stocks Γ x r) (h : Spine Γ I m x r a) :
    TapPrice.Stable Γ I m x r a := by
  induction r generalizing a with
  | leaf B b =>
    change a = x b at h
    subst a
    exact ⟨hz,fun _ => rfl⟩
  | node J g l r il ir =>
    obtain ⟨u,v,p,q,h⟩ := h
    refine ⟨h.1,?_⟩
    intro Q _ _ Δ j e
    exact ⟨_,_,(il hz.1 p).2 e,(ir hz.2 q).2 e,h.2 e⟩

theorem install_spine {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (ho : Situated I r) (hx : Stocks Γ x r) (m : δ → ∀ i, G i →+ G i →+ G i) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u) (a : Signal Q G),
      FreePath Γ Δ j b ∧ Floor Δ (rootSector r) a ∧ Spine Δ I m (pull x j) r a := by
  induction r generalizing P with
  | leaf B b => exact ⟨_,_,_,_,_,_,x b,.start,hx,rfl⟩
  | node J g l r il ir =>
    obtain ⟨Q,_,_,Δ,j,_,y,p,fy,hy⟩ := il ho.2.2.1 hx.1
    obtain ⟨Q',_,_,Ξ,i,_,z,p',fz,hz⟩ :=
      ir ho.2.2.2 (stocks_pull hx.2 (extends_free p))
    let a := fun n => y n ∘ i n
    have fa : Floor Ξ (rootSector l) a := floor_pull (x := y) fy (extends_free p')
    have fb : Floor Ξ I z := by
      refine ⟨?_,fz.2⟩
      filter_upwards [fz.1] with n hn
      exact hn.mono (ambient ho.2.2.2)
    have xy : Floor Ξ I (gate (m g) a z) :=
      DoubleGate.combine (ambient ho.2.2.1) fa fb (fun n s t => m g n s t)
    obtain ⟨Q'',_,_,Λ,w,_,c,p'',hw⟩ := attach_one hc ho.1 xy
    have ha := spine_pull hy ((extends_free p').trans (extends_free p''))
    have hb := spine_pull hz (extends_free p'')
    refine ⟨Q'',_,_,Λ,_,_,c,compose (compose p p') p'',hw.1,?_⟩
    exact ⟨fun n => a n ∘ w n,fun n => z n ∘ w n,ha,hb,hw⟩

def Compatible (m : δ → ∀ i, G i →+ G i →+ G i)
    (m' : δ → ∀ i, N i →+ N i →+ N i) (k : ℕ) (π : ∀ i, G i →+ R i)
    (ψ : ℕ → ∀ i, N i →+ F i) :=
  (∀ g i u v, π i (m g i u v) = π i u * π i v) ∧
  ∀ g i u v n, n ≤ k → ψ n i (m' g i u v) =
    convolve n (fun j => ψ j i u) (fun j => ψ j i v)

theorem project_spines {π : ∀ i, G i →+ R i} {ψ : ℕ → ∀ i, N i →+ F i}
    {X : Source β P R} {len : β → ℕ}
    (ho : Situated I r) (comp : Compatible m m' k π ψ)
    (leaf : ∀ b, (fun i => π i ∘ x b i) = wordAt k t X b)
    (dig : ∀ b n, n ≤ k → (fun i => ψ n i ∘ x' b i) = leafAt len q X b n)
    (ha : Spine Γ I m x r a) (hb : Spine Γ I m' x' r a') :
    Reads Γ I k len t q X r (fun i => π i ∘ a i) (fun n i => ψ n i ∘ a' i) := by
  induction r generalizing a a' with
  | leaf B b =>
    change a = x b at ha
    change a' = x' b at hb
    subst a a'
    exact ⟨leaf b,dig b⟩
  | node J g l r il ir =>
    obtain ⟨u,v,p₁,p₂,h⟩ := ha
    obtain ⟨u',v',p₁',p₂',h'⟩ := hb
    refine ⟨_,_,_,_,il ho.2.2.1 p₁ p₁',ir ho.2.2.2 p₂ p₂',?_,fun n hn => ?_⟩
    · have e := DoubleGate.via_map ho.1 h π
      have eq : (fun i => π i ∘ gate (m g) u v i) =
          multiply (fun i => π i ∘ u i) (fun i => π i ∘ v i) := by
        funext i p
        exact comp.1 g i _ _
      rw [eq] at e
      exact e
    · have e := DoubleGate.via_map ho.1 h' (ψ n)
      have eq : (fun i => ψ n i ∘ gate (m' g) u' v' i) =
          coeff (fun j i => ψ j i ∘ u' i) (fun j i => ψ j i ∘ v' i) n := by
        funext i p
        exact comp.2 g i _ _ n hn
      rw [eq] at e
      exact e

theorem paired {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (ho : Situated I r) (hx : Stocks Γ x r) (hy : Stocks Γ x' r)
    (m : δ → ∀ i, G i →+ G i →+ G i) (m' : δ → ∀ i, N i →+ N i →+ N i) :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (b : Asymptotic u) (a : Signal Q G) (a' : Signal Q N),
      FreePath Γ Δ j b ∧ Spine Δ I m (pull x j) r a ∧ Spine Δ I m' (pull x' j) r a' := by
  obtain ⟨Q,_,_,Δ,j,_,y,p,_,hy₁⟩ := install_spine hc ho hx m
  obtain ⟨Q',_,_,Λ,i,_,z,p',_,hz⟩ :=
    install_spine hc ho (stocks_pull hy (extends_free p)) m'
  have hy₂ := spine_pull hy₁ (extends_free p')
  exact ⟨Q',_,_,Λ,_,_,_,_,compose p p',hy₂,hz⟩

end
end Erdos366.AgreeGate
namespace Erdos366.AgreeGate
open Erdos366.ForestGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α β δ κ : Type} {u : Ultrafilter α} {T : Series u}
    {I : Sector} {r : Tree β δ} [Fintype β] {V : Type} [Fintype V] {A : V → Type}
    [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    {v : κ → V} {d : β → V → ℕ}
    {k : κ → ℕ} {K D ε ρ : κ → ℝ} {h Z : ℝ} {c : κ → β → ℝ} {tag : β → Sector}
    {R : κ → α → Type} [∀ a i, CommRing (R a i)] [∀ a i, Finite (R a i)]
    {F : κ → α → Type} [∀ a i, Field (F a i)] [∀ a i, Finite (F a i)]
    {t : ∀ a i, R a i} {q : ∀ a i, R a i →+* F a i}
    {f : ∀ a b, ℕ → ∀ i, Words A (d b) → R a i}

variable {G N : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (N i)] [∀ i, AddCommGroup (N i)]
    {m : δ → ∀ i, G i →+ G i →+ G i} {m' : δ → ∀ i, N i →+ N i →+ N i}
    {π : ∀ a i, G i →+ R a i} {ψ : ∀ a, ℕ → ∀ i, N i →+ F a i}
    {L : β → Type} [∀ n, Fintype (L n)]
    {ι ι' : Type} [Fintype ι] [Fintype ι']
    {g : ∀ n, L n → Vec ι} {g' : ∀ n, L n → Vec ι'}
    {readout : ∀ n, Vec ι → Words A (d n)} {readout' : ∀ n, Vec ι' → Words A (d n)}
    {code : Codes g d readout} {code' : Codes g' d readout'}
    {φ : ∀ i, Vec ι →+ G i} {φ' : ∀ i, Vec ι' →+ N i}

omit [Fintype ι] [Fintype ι'] in
theorem slopes (k : κ → ℕ) (K : κ → ℝ) (l : ∀ a, 0 < K a) (lt : ∀ a, (k a:ℝ) < K a) :
    ∀ a, 1 - (k a:ℝ) / K a ∈ Set.Icc (0:ℝ) 1 := by
  intro a
  exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (lt a).le (l a).le),
    sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (l a).le)⟩

/-- The hypotheses on the arithmetic data are equations at leaves and
homomorphism laws on a single product. Neither a comparison plan nor
the existence of a simultaneous evaluation is an assumption. -/
theorem matches_of_maps (T : Series u) {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (hz : 0 ≤ Z) (ho : Ordered I r) (lab : labels tag r)
    (l : List κ)
    (ep : ∀ a, ε a ≤ ρ a) (eh : ∀ a, h ≤ (ρ a-ε a)*Z)
    (cap : ∀ a, Limits r (c a) (k a) (K a) (D a) (ε a) (ρ a))
    (hd : ∀ a b u, (d b u:ℝ) ≤ D a) (hlen : ∀ a b, (d b (v a):ℝ) = c a b*K a)
    (one : ∀ a, localLift (f a) (v a))
    (sur : ∀ a i, Function.Surjective (q a i))
    (md : ∀ a i r, q a i r = 0 ↔ t a i ∣ r)
    (last : ∀ a i, t a i ^ k a ≠ 0) (zero : ∀ a i, t a i ^ (k a+1) = 0)
    (comp : ∀ a, Compatible m m' (k a) (π a) (ψ a))
    (leaf : ∀ a b i y, π a i (φ i (g b (decode code y b))) =
        ((List.finRange (k a+1)).map fun n : Fin (k a+1) =>
          t a i ^ n.val * f a b n.val i (y b)).sum)
    (dig : ∀ a b i y n, n ≤ k a → ψ a n i (φ' i (g' b (decode code' y b))) =
        if n < d b (v a) then q a i (f a b n i (y b)) else 0) :
    let s := fun a => 1 - (k a:ℝ)/K a
    let hs := slopes k K (fun a => (cap a).length) (fun a => (cap a).position)
    GuardShift.Matches (GuardShift.Quote T tag code I m φ r π l h s hs)
      (GuardShift.Quote T tag code' I m' φ' r (fun a => ψ a (k a)) l h s hs) Z := by
  intro s hs x p hx first
  have hxs : Z ≤ x := by rcases hx with rfl | rfl <;> linarith
  have u₁ := recovered_inputs T code lab (le_refl |x|) φ
  have u₂ := recovered_inputs T code' lab (le_refl |x|) φ'
  have o := situated_of_ordered ho
  obtain ⟨Q,_,_,Δ,j,b,w,w',path,a₁,a₂⟩ := paired hc o u₁ u₂ m m'
  have e := extends_free path
  have p₁ := spine_stable (stocks_pull u₁ e) a₁
  have p₂ := spine_stable (stocks_pull u₂ e) a₂
  have eq := read_eq (ha := heights_le h hs x |x|) (π := π) (q := l) ho u₁ first path p₁
  have alt := arbitrary_list (v := v) (d := d) (t := t) (q := q) (r := fun _ => r)
    (z := fun a i => π a i ∘ w i) (w := fun a n i => ψ a n i ∘ w' i)
    hc e hz hxs (fun _ => o) (fun _ => lab) l ep eh cap hd hlen one sur md last zero
    (fun a _ => project_spines o (comp a)
      (fun l => by funext i y;exact leaf a l i (j i y))
      (fun l n hn => by funext i y;exact dig a l i (j i y) n hn) a₁ a₂) Δ.ext_refl
  refine ⟨Q,_,_,Δ,j,b,w',path,p₂,?_⟩
  rw [← eq]
  change sequential (asks T (fun a i => π a i ∘ w i) l
    (fun a => GateExpansion.bill h (k a) (K a) x)) Δ (fun _ => id) = _
  rw [alt]
  simp only [menu,Erdos366.DigitMotion.targets,joint,asks,List.map_map,Function.comp_def,
    sendRequest,point,tapTest,ticket,GateExpansion.bill,heights,s]

end
end Erdos366.AgreeGate
