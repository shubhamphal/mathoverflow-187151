module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

namespace Mathoverflow187151

def shift {α : Type*} (x : ℤ → α) : ℤ → α := fun i => x (i + 1)

def IsSubshift {α : Type*} [TopologicalSpace α] (X : Set (ℤ → α)) : Prop :=
  IsClosed X ∧ X.Nonempty ∧ ∀ x : ℤ → α, x ∈ X ↔ shift x ∈ X

def OccursAt {α : Type*} (w : List α) (x : ℤ → α) (j : ℤ) : Prop :=
  ∀ i : Fin w.length, x (j + (i.1 : ℤ)) = w.get i

def Occurs {α : Type*} (w : List α) (x : ℤ → α) : Prop :=
  ∃ j : ℤ, OccursAt w x j

def cylinder {α : Type*} (w : List α) : Set (ℤ → α) :=
  {x : ℤ → α | OccursAt w x 0}

def IsAdmissible {α : Type*} (X : Set (ℤ → α)) (w : List α) : Prop :=
  ∃ x ∈ X, OccursAt w x 0

def IsForbiddenPresentation {α : Type*} (X : Set (ℤ → α)) (F : ℕ → List α) : Prop :=
  (∀ i : ℕ, F i ≠ []) ∧ ∀ x : ℤ → α, x ∈ X ↔ ∀ i : ℕ, ¬ Occurs (F i) x

def upperShift {α : Type*} (F : ℕ → List α) (n : ℕ) : Set (ℤ → α) :=
  {x : ℤ → α | ∀ i < n, ¬ Occurs (F i) x}

def MatchesTransitionAt {α : Type*} (t : List α × α) (x : ℤ → α) (j : ℤ) : Prop :=
  t.1 ≠ [] ∧ OccursAt t.1 x (j - (t.1.length : ℤ)) ∧ x j = t.2

def IsTransitionPresentation {α : Type*} (X : Set (ℤ → α)) (T : ℕ → List α × α)
    (N : α → ℕ) : Prop :=
  (∀ i : ℕ, (T i).1 ≠ [] ∧ (T i).1.length ≤ N (T i).2) ∧
    ∀ x : ℤ → α, x ∈ X ↔ ∀ j : ℤ, ∃ i : ℕ, MatchesTransitionAt (T i) x j

def lowerShift {α : Type*} (T : ℕ → List α × α) (n : ℕ) : Set (ℤ → α) :=
  {x : ℤ → α | ∀ j : ℤ, ∃ i < n, MatchesTransitionAt (T i) x j}

def HasBoundedMemory {α : Type*} (X : Set (ℤ → α)) : Prop :=
  ∃ (T : ℕ → List α × α) (N : α → ℕ) (M : ℕ),
    IsTransitionPresentation X T N ∧ ∀ a : α, N a ≤ M

def IsHistoryFreeAfter {α : Type*} (T : ℕ → List α × α) (start : ℕ) (w : List α) : Prop :=
  ∀ p : Fin w.length, start ≤ p.1 →
    ∃ i : ℕ, (T i).1 ≠ [] ∧ (T i).1.length ≤ p.1 ∧
      (w.take p.1).drop (p.1 - (T i).1.length) = (T i).1 ∧ w.get p = (T i).2

def IsStronglyTransitionMixing {α : Type*} (X : Set (ℤ → α))
    (T : ℕ → List α × α) : Prop :=
  ∀ a b : List α, a ≠ [] → b ≠ [] → IsAdmissible X a → IsAdmissible X b →
    ∃ u : List α, IsAdmissible X (a ++ u ++ b) ∧ IsHistoryFreeAfter T a.length (a ++ u ++ b)

def IsTopologicallyMixing {α : Type*} [TopologicalSpace α] (Y : Set (ℤ → α)) : Prop :=
  ∀ U V : Set (ℤ → α), IsOpen U → IsOpen V → (Y ∩ U).Nonempty → (Y ∩ V).Nonempty →
    ∃ M : ℕ, ∀ m ≥ M, (Y ∩ U ∩ shift^[m] ⁻¹' V).Nonempty

def clampConfig {α : Type*} [DecidableEq α] (a₀ : α) (A : Finset α) (x : ℤ → α) : ℤ → α :=
  fun j => if x j ∈ A then x j else a₀

def IsHereditaryAt {α : Type*} [DecidableEq α] (X : Set (ℤ → α)) (a₀ : α) : Prop :=
  ∀ A : Finset α, a₀ ∈ A → ∀ x ∈ X, clampConfig a₀ A x ∈ X

noncomputable def birkhoffSum {α : Type*} (φ : (ℤ → α) → ℝ) (n : ℕ) (x : ℤ → α) : ℝ :=
  ∑ k ∈ Finset.range n, φ (shift^[k] x)

def IsLocallyHolder {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : ℤ → α, x 0 = y 0 →
    ∀ k : ℕ, (∀ j : ℤ, |j| ≤ (k : ℤ) → x j = y j) → |φ x - φ y| ≤ C * θ ^ k

def IsTwoCylinderHolder {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : ℤ → α,
    ∀ k : ℕ, 1 ≤ k → (∀ j : ℤ, |j| ≤ (k : ℤ) → x j = y j) → |φ x - φ y| ≤ C * θ ^ k

def HasUniformVanishingVariation {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ x y : ℤ → α,
    (∀ j : ℤ, |j| ≤ (K : ℤ) → x j = y j) → |φ x - φ y| ≤ ε

def IsBoundedAbove {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x : ℤ → α, φ x ≤ M

def IsUniformlyOneSummable {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ s : α → ℝ, (∀ x : ℤ → α, φ x ≤ s (x 0)) ∧ Summable (fun a : α => Real.exp (s a))

def IsStronglyOneSummable {α : Type*} (φ : (ℤ → α) → ℝ) : Prop :=
  ∃ s : α → ℝ, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    (∀ x : ℤ → α, φ x ≤ s (x 0)) ∧ Summable (fun a : α => Real.exp (t * s a))

def oneSymbolPotential {α : Type*} (ψ : α → ℝ) (x : ℤ → α) : ℝ := ψ (x 0)

noncomputable def erealLogDiv (z : ENNReal) (L : ℕ) : EReal :=
  if z = 0 then ⊥ else if z = ⊤ then ⊤ else ((Real.log z.toReal / (L : ℝ) : ℝ) : EReal)

noncomputable def growthRate (Z : ℕ → ENNReal) : EReal :=
  Filter.limsup (fun L : ℕ => erealLogDiv (Z L) L) Filter.atTop

noncomputable def wordWeight {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (w : List α) : ENNReal :=
  ⨆ (x : ℤ → α) (_ : x ∈ Y) (_ : OccursAt w x 0),
    ENNReal.ofReal (Real.exp (birkhoffSum φ w.length x))

noncomputable def wordPartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (L : ℕ) : ENNReal :=
  ∑' w : {w : List α // w.length = L}, wordWeight Y φ w.1

noncomputable def topPressure {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ) : EReal :=
  growthRate (wordPartition Y φ)

noncomputable def gurevichPartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (a : α) (L : ℕ) : ENNReal :=
  ∑' x : {x : ℤ → α // x ∈ Y ∧ shift^[L] x = x ∧ x 0 = a},
    ENNReal.ofReal (Real.exp (birkhoffSum φ L x.1))

noncomputable def gurevichPressureAt {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (a : α) : EReal :=
  growthRate (gurevichPartition Y φ a)

noncomputable def gurevichPressure {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ) : EReal :=
  ⨆ a : α, gurevichPressureAt Y φ a

noncomputable def returnPartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (a : α) (L : ℕ) : ENNReal :=
  ∑' w : {w : List α // w.length = L},
    ⨆ (x : ℤ → α) (_ : x ∈ Y) (_ : OccursAt w.1 x 0) (_ : x 0 = a) (_ : x (L : ℤ) = a),
      ENNReal.ofReal (Real.exp (birkhoffSum φ L x))

noncomputable def returnGurevichPressure {α : Type*} (Y : Set (ℤ → α))
    (φ : (ℤ → α) → ℝ) : EReal :=
  ⨆ a : α, growthRate (returnPartition Y φ a)

noncomputable def futurePartition {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (x : ℤ → α) (L : ℕ) : ENNReal :=
  ∑' w : {w : List α // w.length = L},
    ⨆ (y : ℤ → α) (_ : y ∈ Y) (_ : ∀ j : ℤ, j ≤ 0 → y j = x j) (_ : OccursAt w.1 y 1),
      ENNReal.ofReal (Real.exp (birkhoffSum φ L (shift y)))

noncomputable def conditionedFuturePressure {α : Type*} (Y : Set (ℤ → α)) (φ : (ℤ → α) → ℝ)
    (x : ℤ → α) : EReal :=
  growthRate (futurePartition Y φ x)

def IsShiftInvariantProb {α : Type*} [MeasurableSpace α] (X : Set (ℤ → α))
    (μ : MeasureTheory.Measure (ℤ → α)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧ MeasureTheory.Measure.map shift μ = μ

noncomputable def blockEntropy {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure (ℤ → α)) (L : ℕ) : ENNReal :=
  ∑' w : {w : List α // w.length = L},
    ENNReal.ofReal (Real.negMulLog (μ.real (cylinder w.1)))

noncomputable def ksEntropy {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure (ℤ → α)) : ENNReal :=
  ⨅ L : {L : ℕ // 0 < L}, blockEntropy μ L.1 / (L.1 : ENNReal)

noncomputable def variationalPressure {α : Type*} [MeasurableSpace α] (X : Set (ℤ → α))
    (φ : (ℤ → α) → ℝ) : EReal :=
  ⨆ (μ : MeasureTheory.Measure (ℤ → α))
    (_ : IsShiftInvariantProb X μ ∧ MeasureTheory.Integrable φ μ),
    (ksEntropy μ).toEReal + ((∫ x, φ x ∂μ : ℝ) : EReal)

def IsEquilibriumState {α : Type*} [MeasurableSpace α] (X : Set (ℤ → α))
    (φ : (ℤ → α) → ℝ) (μ : MeasureTheory.Measure (ℤ → α)) : Prop :=
  IsShiftInvariantProb X μ ∧ MeasureTheory.Integrable φ μ ∧
    (ksEntropy μ).toEReal + ((∫ x, φ x ∂μ : ℝ) : EReal) = variationalPressure X φ

def renewalShift : Set (ℤ → ℕ) :=
  {x : ℤ → ℕ | ∀ j : ℤ, 0 < x j → ∀ d : ℕ, 1 ≤ d → d ≤ x j → x (j - (d : ℤ)) = 0}

def renewalTrunc (M : ℕ) : Set (ℤ → ℕ) :=
  {x ∈ renewalShift | ∀ j : ℤ, x j ≤ M}

def renewalMemory (a : ℕ) : ℕ := if a = 0 then 1 else a

def renewalForbidden (i : ℕ) : List ℕ :=
  let p := i.unpair
  let q := p.2.unpair
  let m := q.1
  let d := min q.2 m
  (p.1 + 1) :: (List.replicate d 0 ++ [m + 1])

def renewalTransition (i : ℕ) : List ℕ × ℕ :=
  if i % 2 = 0 then ([i / 2], 0) else (List.replicate (i / 2 + 1) 0, i / 2 + 1)

def diagPotential (c γ B : ℝ) (x : ℤ → ℕ) : ℝ :=
  if x 0 = 0 then c
  else if x (-1) = x 0 then c + B
  else c - (x 0 : ℝ) * γ

noncomputable def powerDecayPotential (s : ℝ) (x : ℤ → ℕ) : ℝ :=
  if x 0 = 0 then 0 else -s * Real.log (1 + (x 0 : ℝ))

inductive CascadeSym : Type
  | zero : CascadeSym
  | one : CascadeSym
  | level : ℕ → CascadeSym

def cascadeWindowValid (m : ℕ) (w : List CascadeSym) : Prop :=
  w.length = 3 ^ (m + 2) ∧
    ((∃ r : ℕ, m + 1 ≤ r ∧ CascadeSym.level r ∈ w) ∨
      3 ^ (m + 1) ≤ w.countP (fun s => match s with | .zero => true | _ => false))

def cascadeShift : Set (ℤ → CascadeSym) :=
  {x : ℤ → CascadeSym | ∀ j : ℤ, ∀ m : ℕ, x j = CascadeSym.level m →
    cascadeWindowValid m
      ((List.range (3 ^ (m + 2))).map (fun k => x (j - ((3 ^ (m + 2) - k : ℕ) : ℤ))))}

def cascadeTrunc (M : ℕ) : Set (ℤ → CascadeSym) :=
  {x ∈ cascadeShift | ∀ j : ℤ, ∀ r : ℕ, x j = CascadeSym.level r → r < M}

def cascadeMemory : CascadeSym → ℕ
  | .zero => 1
  | .one => 1
  | .level m => 3 ^ (m + 2)

def decodeCascadeSym : ℕ → CascadeSym
  | 0 => .zero
  | 1 => .one
  | r + 2 => .level r

def decodeCascadeWord (b : ℕ) : ℕ → ℕ → List CascadeSym
  | 0, _ => []
  | L + 1, code => decodeCascadeSym (code % b) :: decodeCascadeWord b L (code / b)

def cascadeForbidden (i : ℕ) : List CascadeSym :=
  let p := i.unpair
  let m := p.1
  let w := decodeCascadeWord (m + 3) (3 ^ (m + 2)) p.2
  if Nat.ble (3 ^ (m + 1)) (w.countP (fun s => match s with | .zero => true | _ => false)) then
    List.replicate 9 .one ++ [.level 0]
  else
    w ++ [.level m]

def cascadeTransition (i : ℕ) : List CascadeSym × CascadeSym :=
  if i % 3 = 0 then
    ([decodeCascadeSym (i / 3)], .zero)
  else if i % 3 = 1 then
    ([decodeCascadeSym (i / 3)], .one)
  else
    let p := (i / 3).unpair
    let q := p.2.unpair
    let m := p.1
    let w := decodeCascadeWord (q.1 + 1) (3 ^ (m + 2)) q.2
    if (w.any fun s => match s with | .level r => Nat.ble (m + 1) r | _ => false) ||
        Nat.ble (3 ^ (m + 1)) (w.countP (fun s => match s with | .zero => true | _ => false)) then
      (w, .level m)
    else
      ([.one], .one)

def cascadePotential (A : ℝ) (x : ℤ → CascadeSym) : ℝ :=
  match x 0 with
  | .zero => -10 * A
  | .one => 0
  | .level 0 => A
  | .level (m + 1) => -((m + 2 : ℕ) : ℝ)

section
open Finset Filter Topology MeasureTheory
open Real (exp log negMulLog)
open ENNReal (ofReal)

theorem subshift_of_presentations {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {X : Set (ℤ → α)} {F : ℕ → List α} {T : ℕ → List α × α} {N : α → ℕ}
    (hF : IsForbiddenPresentation X F) (hT : IsTransitionPresentation X T N) :
    IsClosed X ∧ (∀ x : ℤ → α, x ∈ X ↔ shift x ∈ X) ∧
      Antitone (upperShift F) ∧ (⋂ n : ℕ, upperShift F n) = X ∧
      (∀ n : ℕ, IsClosed (upperShift F n) ∧
        ∀ x : ℤ → α, x ∈ upperShift F n ↔ shift x ∈ upperShift F n) ∧
      Monotone (lowerShift T) ∧ (⋃ n : ℕ, lowerShift T n) ⊆ X ∧
      (∀ n : ℕ, IsCompact (lowerShift T n) ∧
        ∀ x : ℤ → α, x ∈ lowerShift T n ↔ shift x ∈ lowerShift T n) := by
  sorry

theorem pressure_approximation_inequalities {α : Type*} {X : Set (ℤ → α)}
    {F : ℕ → List α} {T : ℕ → List α × α} {N : α → ℕ} (φ : (ℤ → α) → ℝ)
    (hF : IsForbiddenPresentation X F) (hT : IsTransitionPresentation X T N) :
    (⨆ n : ℕ, gurevichPressure (lowerShift T n) φ) ≤
        (⨆ n : ℕ, topPressure (lowerShift T n) φ) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) φ) ≤ topPressure X φ ∧
      topPressure X φ ≤ (⨅ n : ℕ, topPressure (upperShift F n) φ) ∧
      (⨆ n : ℕ, gurevichPressure (lowerShift T n) φ) ≤ gurevichPressure X φ ∧
      gurevichPressure X φ ≤ returnGurevichPressure X φ ∧
      returnGurevichPressure X φ ≤ topPressure X φ ∧
      gurevichPressure X φ ≤ (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ∧
      (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ≤
        (⨅ n : ℕ, topPressure (upperShift F n) φ) ∧
      Tendsto (fun n : ℕ => topPressure (lowerShift T n) φ) atTop
        (nhds (⨆ n : ℕ, topPressure (lowerShift T n) φ)) ∧
      Tendsto (fun n : ℕ => gurevichPressure (upperShift F n) φ) atTop
        (nhds (⨅ n : ℕ, gurevichPressure (upperShift F n) φ)) := by
  sorry

theorem lower_limit_presentation_invariance {α : Type*} {X : Set (ℤ → α)}
    {T₁ T₂ : ℕ → List α × α} {N₁ N₂ : α → ℕ} (φ : (ℤ → α) → ℝ)
    (hT₁ : IsTransitionPresentation X T₁ N₁) (hT₂ : IsTransitionPresentation X T₂ N₂) :
    (⨆ n : ℕ, topPressure (lowerShift T₁ n) φ) =
        (⨆ n : ℕ, topPressure (lowerShift T₂ n) φ) ∧
      (⨆ n : ℕ, gurevichPressure (lowerShift T₁ n) φ) =
        (⨆ n : ℕ, gurevichPressure (lowerShift T₂ n) φ) := by
  sorry

theorem variational_le_topPressure {α : Type*} [Countable α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (X : Set (ℤ → α)) {φ : (ℤ → α) → ℝ}
    (hsum : IsUniformlyOneSummable φ) :
    (∀ μ : Measure (ℤ → α), IsShiftInvariantProb X μ → Integrable φ μ →
      ksEntropy μ < ⊤ ∧
        (ksEntropy μ).toEReal + ((∫ x, φ x ∂μ : ℝ) : EReal) ≤ topPressure X φ) ∧
      variationalPressure X φ ≤ topPressure X φ ∧
      topPressure X φ < ⊤ := by
  sorry

theorem renewalShift_presentations_and_mixing :
    IsSubshift renewalShift ∧
      IsForbiddenPresentation renewalShift renewalForbidden ∧
      IsTransitionPresentation renewalShift renewalTransition renewalMemory ∧
      IsStronglyTransitionMixing renewalShift renewalTransition ∧
      IsHereditaryAt renewalShift 0 ∧
      IsTopologicallyMixing renewalShift ∧
      ∀ n : ℕ, IsTopologicallyMixing (upperShift renewalForbidden n) := by
  sorry

theorem renewalShift_not_bounded_memory : ¬ HasBoundedMemory renewalShift := by
  sorry

theorem renewalShift_loop_count :
    gurevichPartition renewalShift 0 1 1 = 0 ∧
      gurevichPartition renewalShift 0 1 2 = 1 ∧
      (∀ L ≥ 3, gurevichPartition renewalShift 0 1 L = (2 : ENNReal) ^ (L - 3)) ∧
      ∀ L ≥ 1, returnPartition renewalShift 0 1 L = gurevichPartition renewalShift 0 1 L := by
  sorry

theorem renewalShift_knacci_lower_entropy :
    ∃ lam : ℕ → ℝ,
      (∀ M ≥ 1, 1 < lam M ∧ lam M < 2 ∧
        (lam M) ^ (M + 1) = ∑ j ∈ range (M + 1), (lam M) ^ j ∧
        lam M < lam (M + 1) ∧
        topPressure (renewalTrunc M) 0 = ((Real.log (lam M) : ℝ) : EReal) ∧
        gurevichPressure (renewalTrunc M) 0 = ((Real.log (lam M) : ℝ) : EReal)) ∧
      Tendsto (fun M : ℕ => Real.log (lam M)) atTop (nhds (Real.log 2)) := by
  sorry

theorem renewalShift_entropy_disproof {F : ℕ → List ℕ} {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ}
    (hF : IsForbiddenPresentation renewalShift F)
    (hT : IsTransitionPresentation renewalShift T N) :
    Tendsto (fun n : ℕ => topPressure (lowerShift T n) 0) atTop
        (nhds ((Real.log 2 : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ => gurevichPressure (lowerShift T n) 0) atTop
        (nhds ((Real.log 2 : ℝ) : EReal)) ∧
      gurevichPressure renewalShift 0 = ((Real.log 2 : ℝ) : EReal) ∧
      (∀ n : ℕ, gurevichPressure (upperShift F n) 0 = ⊤) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) 0) ≠
        (⨅ n : ℕ, gurevichPressure (upperShift F n) 0) := by
  sorry

theorem diagPotential_regularity_and_fullShift_bound (c : ℝ) {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    (∀ x y : ℤ → ℕ, x 0 = y 0 → x (-1) = y (-1) →
        diagPotential c γ B x = diagPotential c γ B y) ∧
      Continuous (diagPotential c γ B) ∧
      IsTwoCylinderHolder (diagPotential c γ B) ∧
      HasUniformVanishingVariation (diagPotential c γ B) ∧
      IsBoundedAbove (diagPotential c γ B) ∧
      (∀ x : ℤ → ℕ, diagPotential c γ B x ≤ max c (c + B)) ∧
      gurevichPressure (Set.univ : Set (ℤ → ℕ)) (diagPotential c γ B) ≤
        returnGurevichPressure (Set.univ : Set (ℤ → ℕ)) (diagPotential c γ B) ∧
      returnGurevichPressure (Set.univ : Set (ℤ → ℕ)) (diagPotential c γ B) ≤
        ((c + Real.log (1 + Real.exp B +
          Real.exp (-γ) / (1 - Real.exp (-γ))) : ℝ) : EReal) := by
  sorry

theorem renewalShift_diagPotential_partition (c γ B : ℝ) :
    gurevichPartition renewalShift (diagPotential c γ B) 1 1 = 0 ∧
      gurevichPartition renewalShift (diagPotential c γ B) 1 2 =
        ENNReal.ofReal (Real.exp (2 * c - γ)) ∧
      (∀ L ≥ 3, gurevichPartition renewalShift (diagPotential c γ B) 1 L =
        ENNReal.ofReal (Real.exp ((L : ℝ) * c - γ) * (1 + Real.exp (-γ)) ^ (L - 3))) ∧
      (∀ L ≥ 1, returnPartition renewalShift (diagPotential c γ B) 1 L =
        gurevichPartition renewalShift (diagPotential c γ B) 1 L) := by
  sorry

theorem renewalShift_diagPotential_lower_limit (c : ℝ) {γ : ℝ} (hγ : 0 < γ) (B : ℝ)
    {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ} (hT : IsTransitionPresentation renewalShift T N) :
    Tendsto (fun n : ℕ => topPressure (lowerShift T n) (diagPotential c γ B)) atTop
        (nhds ((c + Real.log (1 + Real.exp (-γ)) : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ => gurevichPressure (lowerShift T n) (diagPotential c γ B)) atTop
        (nhds ((c + Real.log (1 + Real.exp (-γ)) : ℝ) : EReal)) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) (diagPotential c γ B)) =
        ((c + Real.log (1 + Real.exp (-γ)) : ℝ) : EReal) ∧
      gurevichPressure renewalShift (diagPotential c γ B) =
        ((c + Real.log (1 + Real.exp (-γ)) : ℝ) : EReal) ∧
      (∃ n : ℕ, ⊥ < topPressure (lowerShift T n) (diagPotential c γ B)) := by
  sorry

theorem renewalShift_diagPotential_upper_limit (c : ℝ) {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    (∀ n a : ℕ,
        gurevichPressureAt (upperShift renewalForbidden n) (diagPotential c γ B) a =
          gurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B)) ∧
      (∀ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B) < ⊤) ∧
      Tendsto (fun n : ℕ =>
          gurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B)) atTop
        (nhds ((c + max B (Real.log (1 + Real.exp (-γ))) : ℝ) : EReal)) ∧
      (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B)) =
        ((c + max B (Real.log (1 + Real.exp (-γ))) : ℝ) : EReal) ∧
      Tendsto (fun n : ℕ =>
          returnGurevichPressure (upperShift renewalForbidden n) (diagPotential c γ B)) atTop
        (nhds ((c + max B (Real.log (1 + Real.exp (-γ))) : ℝ) : EReal)) ∧
      (∀ F : ℕ → List ℕ, IsForbiddenPresentation renewalShift F → ∀ n : ℕ,
        ((c + max B (Real.log (1 + Real.exp (-γ))) : ℝ) : EReal) ≤
          gurevichPressure (upperShift F n) (diagPotential c γ B)) := by
  sorry

theorem renewalShift_realizes_full_finite_gap_cone (α β : ℝ) (hαβ : α ≤ β) :
    ∃ φ : (ℤ → ℕ) → ℝ,
      Continuous φ ∧
      IsTwoCylinderHolder φ ∧
      HasUniformVanishingVariation φ ∧
      IsBoundedAbove φ ∧
      gurevichPressure (Set.univ : Set (ℤ → ℕ)) φ < ⊤ ∧
      (∀ n a : ℕ,
        gurevichPressureAt (upperShift renewalForbidden n) φ a =
          gurevichPressure (upperShift renewalForbidden n) φ) ∧
      (∀ n : ℕ, gurevichPressure (upperShift renewalForbidden n) φ < ⊤) ∧
      (∀ (T : ℕ → List ℕ × ℕ) (N : ℕ → ℕ), IsTransitionPresentation renewalShift T N →
        Tendsto (fun n : ℕ => topPressure (lowerShift T n) φ) atTop (nhds (α : EReal)) ∧
          (⨆ n : ℕ, topPressure (lowerShift T n) φ) = (α : EReal) ∧
          (∃ n : ℕ, ⊥ < topPressure (lowerShift T n) φ)) ∧
      gurevichPressure renewalShift φ = (α : EReal) ∧
      Tendsto (fun n : ℕ => gurevichPressure (upperShift renewalForbidden n) φ) atTop
        (nhds (β : EReal)) ∧
      (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) φ) = (β : EReal) := by
  sorry

theorem upper_variational_principle {α : Type*} [Countable α] [Nonempty α]
    [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Set (ℤ → α)} {F : ℕ → List α} (hF : IsForbiddenPresentation X F)
    {φ : (ℤ → α) → ℝ} (hsum : IsStronglyOneSummable φ)
    (hvan : HasUniformVanishingVariation φ) :
    Tendsto (fun n : ℕ => topPressure (upperShift F n) φ) atTop
        (nhds (variationalPressure X φ)) ∧
      (⨅ n : ℕ, topPressure (upperShift F n) φ) = variationalPressure X φ ∧
      topPressure X φ = variationalPressure X φ ∧
      variationalPressure X φ < ⊤ ∧
      (⊥ < variationalPressure X φ → ∃ μ : Measure (ℤ → α), IsEquilibriumState X φ μ) := by
  sorry

theorem hereditary_seven_way_coincidence {α : Type*} [Countable α] [Nonempty α] [DecidableEq α]
    [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Set (ℤ → α)} {F : ℕ → List α} {T : ℕ → List α × α} {N : α → ℕ} {a₀ : α}
    (hne : X.Nonempty) (hF : IsForbiddenPresentation X F)
    (hT : IsTransitionPresentation X T N) (hmix : IsStronglyTransitionMixing X T)
    (hher : IsHereditaryAt X a₀) {φ : (ℤ → α) → ℝ}
    (hH : IsLocallyHolder φ) (hsum : IsStronglyOneSummable φ) :
    let P := variationalPressure X φ
    Tendsto (fun n : ℕ => topPressure (lowerShift T n) φ) atTop (nhds P) ∧
      Tendsto (fun n : ℕ => gurevichPressure (lowerShift T n) φ) atTop (nhds P) ∧
      Tendsto (fun n : ℕ => gurevichPressure (upperShift F n) φ) atTop (nhds P) ∧
      Tendsto (fun n : ℕ => topPressure (upperShift F n) φ) atTop (nhds P) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) φ) = (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ∧
      gurevichPressure X φ = P ∧
      returnGurevichPressure X φ = P ∧
      topPressure X φ = P ∧
      P < ⊤ ∧
      (⊥ < P → ∃ μ : Measure (ℤ → α), IsEquilibriumState X φ μ) := by
  sorry

theorem renewalShift_var1_finite_coincidence {F : ℕ → List ℕ} {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ}
    (hF : IsForbiddenPresentation renewalShift F)
    (hT : IsTransitionPresentation renewalShift T N)
    (hmix : IsStronglyTransitionMixing renewalShift T)
    {φ : (ℤ → ℕ) → ℝ} (hH : IsLocallyHolder φ)
    (hfin : ∃ n₀ : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      gurevichPressure (upperShift F n₀) (fun x => t * φ x) < ⊤) :
    IsStronglyOneSummable φ ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) φ) = (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ∧
      (⨆ n : ℕ, topPressure (lowerShift T n) φ) = variationalPressure renewalShift φ ∧
      variationalPressure renewalShift φ < ⊤ := by
  sorry

theorem cascadeShift_presentations_and_mixing [TopologicalSpace CascadeSym]
    [DiscreteTopology CascadeSym] :
    IsSubshift cascadeShift ∧
      IsForbiddenPresentation cascadeShift cascadeForbidden ∧
      IsTransitionPresentation cascadeShift cascadeTransition cascadeMemory ∧
      IsStronglyTransitionMixing cascadeShift cascadeTransition ∧
      ¬ HasBoundedMemory cascadeShift ∧
      IsTopologicallyMixing cascadeShift ∧
      (∀ n : ℕ, IsTopologicallyMixing (upperShift cascadeForbidden n)) := by
  sorry

theorem cascadeShift_oneSymbol_summable_disproof [TopologicalSpace CascadeSym]
    [DiscreteTopology CascadeSym] [MeasurableSpace CascadeSym]
    [MeasurableSingletonClass CascadeSym] {A : ℝ} (hA : 0 < A) :
    let φ := cascadePotential A
    let cap : ℝ := if 2 ≤ A then Real.log (5 / 2) else Real.log (7 / 2)
    Continuous φ ∧
      IsLocallyHolder φ ∧
      HasUniformVanishingVariation φ ∧
      IsBoundedAbove φ ∧
      IsUniformlyOneSummable φ ∧
      IsStronglyOneSummable φ ∧
      (∀ n : ℕ, ∀ s : CascadeSym,
        gurevichPressureAt (upperShift cascadeForbidden n) φ s =
          gurevichPressure (upperShift cascadeForbidden n) φ) ∧
      (∀ n : ℕ, gurevichPressure (upperShift cascadeForbidden n) φ < ⊤) ∧
      (∀ (T : ℕ → List CascadeSym × CascadeSym) (N : CascadeSym → ℕ),
        IsTransitionPresentation cascadeShift T N →
          (⨆ n : ℕ, topPressure (lowerShift T n) φ) ≤ (cap : EReal) ∧
            (∃ n : ℕ, ⊥ < topPressure (lowerShift T n) φ)) ∧
      gurevichPressure cascadeShift φ ≤ (cap : EReal) ∧
      (((2 / 3) * A - 5 / 6 : ℝ) : EReal) ≤ returnGurevichPressure cascadeShift φ ∧
      returnGurevichPressure cascadeShift φ ≤ variationalPressure cascadeShift φ ∧
      topPressure cascadeShift φ = variationalPressure cascadeShift φ ∧
      variationalPressure cascadeShift φ < ⊤ ∧
      (∀ F : ℕ → List CascadeSym, IsForbiddenPresentation cascadeShift F →
        (((2 / 3) * A - 5 / 6 : ℝ) : EReal) ≤ (⨅ n : ℕ, gurevichPressure (upperShift F n) φ) ∧
          (⨅ n : ℕ, topPressure (upperShift F n) φ) = variationalPressure cascadeShift φ) ∧
      (∃ μ : Measure (ℤ → CascadeSym), IsEquilibriumState cascadeShift φ μ) := by
  sorry

theorem cascadeShift_arbitrarily_large_summable_gap [TopologicalSpace CascadeSym]
    [DiscreteTopology CascadeSym] [MeasurableSpace CascadeSym]
    [MeasurableSingletonClass CascadeSym] (G : ℝ) :
    ∃ A ≥ (2 : ℝ),
      (∀ (F : ℕ → List CascadeSym) (T : ℕ → List CascadeSym × CascadeSym)
        (N : CascadeSym → ℕ),
        IsForbiddenPresentation cascadeShift F →
        IsTransitionPresentation cascadeShift T N →
          (⨆ n : ℕ, topPressure (lowerShift T n) (cascadePotential A)) ≤
              ((Real.log (5 / 2) : ℝ) : EReal) ∧
            ((Real.log (5 / 2) + max 0 G + 1 : ℝ) : EReal) ≤
              (⨅ n : ℕ, gurevichPressure (upperShift F n) (cascadePotential A))) ∧
      (∀ n : ℕ, gurevichPressure (upperShift cascadeForbidden n) (cascadePotential A) < ⊤) := by
  sorry

theorem renewalShift_oneSymbol_coincidence_iff {ψ : ℕ → ℝ}
    (hbd : IsBoundedAbove (oneSymbolPotential ψ))
    {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ} (hT : IsTransitionPresentation renewalShift T N) :
    ((⨆ n : ℕ, topPressure (lowerShift T n) (oneSymbolPotential ψ)) =
        (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (oneSymbolPotential ψ)) ↔
      Summable (fun a : ℕ => Real.exp (ψ a))) ∧
    (¬ Summable (fun a : ℕ => Real.exp (ψ a)) →
      (⨆ n : ℕ, topPressure (lowerShift T n) (oneSymbolPotential ψ)) < ⊤ ∧
        ∀ (F : ℕ → List ℕ), IsForbiddenPresentation renewalShift F → ∀ n : ℕ,
          gurevichPressure (upperShift F n) (oneSymbolPotential ψ) = ⊤) := by
  sorry

theorem renewalShift_powerDecay_phase_transition {s : ℝ} (hs : 0 < s)
    {T : ℕ → List ℕ × ℕ} {N : ℕ → ℕ} (hT : IsTransitionPresentation renewalShift T N) :
    Continuous (powerDecayPotential s) ∧
      IsLocallyHolder (powerDecayPotential s) ∧
      IsBoundedAbove (powerDecayPotential s) ∧
      (s ≤ 1 →
        (⨆ n : ℕ, topPressure (lowerShift T n) (powerDecayPotential s)) < ⊤ ∧
        (∀ F : ℕ → List ℕ, IsForbiddenPresentation renewalShift F → ∀ n : ℕ,
          gurevichPressure (upperShift F n) (powerDecayPotential s) = ⊤) ∧
        (⨆ n : ℕ, topPressure (lowerShift T n) (powerDecayPotential s)) ≠
          (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (powerDecayPotential s))) ∧
      (1 < s →
        IsStronglyOneSummable (powerDecayPotential s) ∧
        ∃ p ∈ Set.Ioo (0 : ℝ) (Real.log 2),
          (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ (-s) * Real.exp (-((m + 2 : ℕ) : ℝ) * p)) =
            1 - Real.exp (-p) ∧
          (⨆ n : ℕ, topPressure (lowerShift T n) (powerDecayPotential s)) = (p : EReal) ∧
          (⨅ n : ℕ, gurevichPressure (upperShift renewalForbidden n) (powerDecayPotential s)) =
            (p : EReal) ∧
          variationalPressure renewalShift (powerDecayPotential s) = (p : EReal) ∧
          (∃ μ : Measure (ℤ → ℕ), IsEquilibriumState renewalShift (powerDecayPotential s) μ)) := by
  sorry

theorem renewalShift_conditioned_future_past_dependence :
    conditionedFuturePressure renewalShift 0 (fun _ : ℤ => 0) = ⊤ ∧
      ∀ x ∈ renewalShift, 1 ≤ x 0 →
        conditionedFuturePressure renewalShift 0 x = ((Real.log 2 : ℝ) : EReal) := by
  sorry

theorem mathoverflow_187151 :
    ¬ (∀ (α : Type) [Countable α] [Nonempty α] [TopologicalSpace α] [DiscreteTopology α]
        (X : Set (ℤ → α)) (F : ℕ → List α) (T : ℕ → List α × α) (N : α → ℕ)
        (φ : (ℤ → α) → ℝ),
        IsSubshift X →
        IsTopologicallyMixing X →
        IsForbiddenPresentation X F →
        (∀ n : ℕ, IsTopologicallyMixing (upperShift F n)) →
        IsTransitionPresentation X T N →
        IsStronglyTransitionMixing X T →
        Continuous φ →
        IsLocallyHolder φ →
        IsBoundedAbove φ →
        (∀ n : ℕ, ∀ a : α, gurevichPressureAt (upperShift F n) φ a =
          gurevichPressure (upperShift F n) φ) →
        (∀ n : ℕ, gurevichPressure (upperShift F n) φ < ⊤) →
        (∃ n : ℕ, ⊥ < topPressure (lowerShift T n) φ) →
        (⨆ n : ℕ, topPressure (lowerShift T n) φ) =
          (⨅ n : ℕ, gurevichPressure (upperShift F n) φ)) := by
  sorry

end
end Mathoverflow187151

end
