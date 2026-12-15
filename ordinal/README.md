# IHMS2 与完全二阶算术的证明论序数

有限标准 IHMS2 矩阵的序型恰为 $|Z_2|$。下列两个等式均在 Lean 中证明，入口为 [IHMS2Z2.lean](IHMS2Z2.lean)。

The finite standard IHMS2 matrices, including the empty matrix, have order type $|Z_2|$. Adjoining the maximum `Limit` adds one final point. Both equalities use Adam Goucher's definition of the proof-theoretic ordinal of full second-order arithmetic.

```lean
import IHMS2Z2

open IHMS2 IHMS2.OrdinalComparison Z2BM4

example : ihms2Ordinal = z2Ordinal := ihms2_eq_z2
example : Ordinal.type Public.smaller = z2Ordinal + 1 := type_with_limit
example : ihms2Ordinal = bm4Ordinal := ihms2_eq_z2.trans z2_eq_bm4
```

## 复现 / Reproduction

从仓库根目录进入本目录。使用 elan 时，[lean-toolchain](lean-toolchain) 选取 Lean 4.33.0-rc1。[lake-manifest.json](lake-manifest.json) 固定了 Mathlib 和上游依赖。首次构建需联网获取依赖，第二条命令下载所需 Mathlib 模块的编译缓存。

```sh
cd ordinal
lake exe cache get Mathlib.Computability.RE Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family Mathlib.SetTheory.Ordinal.Rank Mathlib.Computability.Primrec.List
lake build
lake env lean Check.lean
lake env leanchecker --fresh IHMS2Z2
```

[Check.lean](Check.lean) 展开两端定义，检查定理类型和公理依赖，并从等号推出 BM4 等式和每个固定行界的严格上界。两个主定理的 `#print axioms` 都只列出 `propext`、`Classical.choice` 和 `Quot.sound`。最后一条命令用 Lean 自带的内核从空环境重放主模块及其导入的声明。

子项目直接使用 [IHMS2](../IHMS2/) 中的良序源码，和根项目分别构建。单独验证根项目的良序证明只需 [Lean 4.20.0](../README.md)。

## 等号两端

- [ihms2Ordinal](IHMS2Z2/BM4OrdinalComparison.lean) 是 `Ordinal.type earlier`。其中 [Forest.Std A](IHMS2Bounds/SingleTrees.lean) 即 [Public.Standard (some A)](../IHMS2/LimitTerms.lean)。次序为矩阵的列优先字典序，行数可以任意有限。`none` 单独表示 `Limit`。
- [z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean#L19-L52) 是自然数上递归线性序的序型上确界。每个纳入上确界的表示给出算术比较公式，以及完全二阶算术中该公式的最小元原理的 Hilbert 推导。递归性指公式在标准自然数上定义的关系可计算。

## 证明路线 / Proof map

1. **下界。** [BM4Bridge](IHMS2Bounds/BM4Bridge.lean) 将生成的 Bashicu 矩阵编码为标准 IHMS2 矩阵，并保持严格次序。[lower](IHMS2Z2/BM4OrdinalComparison.lean) 结合 Adam Goucher 的 [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean) 得到 $|Z_2|\leq\operatorname{otp}(\mathrm{IHMS2})$。
2. **固定行界。** [finite_sup 和 equality_iff_strict_rows](IHMS2Z2/BM4OrdinalSegments.lean) 把反向上界化为每个固定行界 $m$ 下的序型严格小于 $|Z_2|$。行界只约束最终矩阵。零行和一行直接处理，其余行界使用同一个参数化证明。
3. **从矩阵到首树。** [算术表示](IHMS2Z2/BM4HistoryForest.lean) 用展开历史表示首树比较。[森林归约](IHMS2Z2/BM4HistoryForestMinimum.lean) 将首树的最小元论证传回完整比较。[ProvenCover 与 ProvenCopy](IHMS2Z2/BM4InternalGuard.lean) 记录所需的对象理论推导。
4. **模型内的良序证明。** 在任意所需的二阶算术模型中，[内部模型](IHMS2Z2/BM4ChartInnerModel.lean) 保留数部和指定实数。[依赖选择](IHMS2Z2/BM4ChartDependentChoice.lean) 与[逐界归约](IHMS2Z2/BM4ChartUpperBound.lean) 把可能的反例带到可以逐层分析的环境。证明在模型内处理自然数编码，涵盖非标准模型。
5. **所有行。** [同标签观察](IHMS2Z2/BM4ChartObservationFacts.lean) 用共同阈值比较返回支路。[向上](IHMS2Z2/BM4ChartAscendingLevel.lean)和[向下](IHMS2Z2/BM4ChartDescendingLevel.lean)两个引理处理相邻行。[allLevels](IHMS2Z2/BM4ChartAllLevels.lean) 汇合底层、相邻行和末行条件，满足[观察判据](IHMS2Z2/BM4ChartObservationCriterion.lean)的全部前提，得到等号。

### 为什么上界使用的仍是 $Z_2$

中间步骤用到满足真一阶算术的模型。对固定行界，[finiteGuard](IHMS2Z2/BM4InternalArithmetic.lean) 从有限推导中提取一个在标准自然数上为真的算术句 $t$。将比较公式 $p(x,y)$ 改写为 $t\land p(x,y)$，标准自然数上的关系保持不变。在满足 $t$ 的模型中，原推导给出最小元原理。在不满足 $t$ 的模型中，比较关系为空，最小元原理也成立。[guardedMinimum 和 upper](IHMS2Z2/BM4InternalArithmetic.lean) 由此取得所需的 $Z_2$ 推导。

固定行界的结论是 `∀ m, rowOrdinal m < z2Ordinal`。这里没有为每个行界单独确定相应子理论的证明论序数。
