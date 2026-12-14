# IHMS2 标准项的良序性

**定理**　从最大项 `Limit` 出发，每步任选一个自然数下标作基本列展开。所有经有限次展开可达的项，按矩阵的列优先字典序构成良序。每一项只用有限行，定理没有预先固定全局行数上界。

**Theorem.** The IHMS2 standard terms, including `Limit` and the empty matrix, are well-ordered by the column-first lexicographic order. The proof covers all finite row counts and arbitrary natural numbers as fundamental-sequence indices.

[主定理](IHMS2/StandardOrder.lean) · [生成规则](IHMS2/LimitTerms.lean) · [数组实现](IHMS2/LoadedArrays.lean) · [证明导读](PROOF.md)

## 复现

使用 Lean 4.20.0 和随附的标准库。项目没有 Mathlib 或其他外部包依赖。安装带有 Lake 的对应工具链后，在仓库根目录运行

```sh
lake build
lake env lean Check.lean
```

第一条命令从源码构建整个证明。第二条命令显示主要定理的类型和公理依赖，并用两个具体展开检查数组表示。使用 elan 时，项目的 [lean-toolchain](lean-toolchain) 指定版本。

要在自己的 Lean 文件中使用结论，可以写

```lean
import IHMS2

open IHMS2.Public

example : WellFounded smaller :=
  standardWellOrder.1

example (P : Term → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x = y ∨ smaller x y :=
  leastTerm P h
```

## 结论与入口

| Lean 名称 | 内容 |
| --- | --- |
| [`IHMS2.Public.standardWellOrder`](IHMS2/StandardOrder.lean) | 标准项严格序良基、反自反、传递且任意两项可比 |
| [`IHMS2.Public.leastStandard`](IHMS2/StandardOrder.lean) | 任意非空标准项集合存在最小元 |
| [`IHMS2.Engine.reachIff`](IHMS2/ArrayOrder.lean) | 由生成规则定义的项恰为数组程序从最大项可达的项经解码所得 |
| [`IHMS2.Engine.rawNoDescent`](IHMS2/ArrayOrder.lean) | 原始可达数组不存在无穷严格降链 |
| [`IHMS2.Engine.arrayWellOrder`](IHMS2/ArrayWell.lean) | 规范化的数组表示构成良序 |
| [`IHMS2.Engine.fsExact` 和 `fsLess`](IHMS2/ArrayWell.lean) | 数组展开与数学规则一致，非零项每步严格下降 |

## 定理的范围

`none` 表示最大项，`some []` 表示零。列为自然数序列，有限数组在末尾补零后比较。右侧多出的零不改变列的值。用规范表示讨论数组相等，用原始可达数组也能直接排除严格降链。

良序结论允许降链中每两项来自不同的展开路径，因而强于单条基本列迭代终止。证明使用 Lean 的自然数运算。验证范围包括仓库内的数组算法，外部 JavaScript 运行时的数值精度、内存和执行限制不在定理范围内。

[Check.lean](Check.lean) 可独立查看对各结论使用的 `#check` 和 `#print axioms`。证明使用 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound`，没有额外假设 IHMS2 的良序性。
