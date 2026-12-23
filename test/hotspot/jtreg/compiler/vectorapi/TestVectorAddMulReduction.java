/*
 * Copyright (c) 2024, Arm Limited. All rights reserved.
 * DO NOT ALTER OR REMOVE COPYRIGHT NOTICES OR THIS FILE HEADER.
 *
 * This code is free software; you can redistribute it and/or modify it
 * under the terms of the GNU General Public License version 2 only, as
 * published by the Free Software Foundation.
 *
 * This code is distributed in the hope that it will be useful, but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or
 * FITNESS FOR A PARTICULAR PURPOSE.  See the GNU General Public License
 * version 2 for more details (a copy is included in the LICENSE file that
 * accompanied this code).
 *
 * You should have received a copy of the GNU General Public License version
 * 2 along with this work; if not, write to the Free Software Foundation,
 * Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301 USA.
 *
 * Please contact Oracle, 500 Oracle Parkway, Redwood Shores, CA 94065 USA
 * or visit www.oracle.com if you need additional information or have any
 * questions.
 */

package compiler.vectorapi;

import compiler.lib.ir_framework.*;

import jdk.incubator.vector.DoubleVector;
import jdk.incubator.vector.FloatVector;
import jdk.incubator.vector.VectorMask;
import jdk.incubator.vector.VectorOperators;
import jdk.incubator.vector.VectorSpecies;

import java.util.Random;

import jdk.test.lib.Asserts;
import jdk.test.lib.Utils;

/**
 * @test
 * @bug 8320725 8391945
 * @key randomness
 * @library /test/lib /
 * @summary Verify non-strictly ordered AddReductionVF/VD and MulReductionVF/VD
 *          nodes are generated for masked and unmasked Vector API reductions
 * @modules jdk.incubator.vector
 * @run driver compiler.vectorapi.TestVectorAddMulReduction
 */

public class TestVectorAddMulReduction {

    private static final int SIZE = 1024;
    private static final Random RD = Utils.getRandomInstance();

    private static float[] fa;
    private static float fres;
    private static double[] da;
    private static double dres;
    private static boolean[] ma;

    static {
        fa = new float[SIZE];
        da = new double[SIZE];
        ma = new boolean[SIZE];
        fres = 1;
        dres = 1;
        for (int i = 0; i < SIZE; i++) {
            fa[i] = RD.nextFloat();
            da[i] = RD.nextDouble();
            ma[i] = RD.nextBoolean();
        }
    }

    // Test add reduction operation for floats
    @ForceInline
    public static void testFloatAddKernel(VectorSpecies SPECIES, float[] f) {
        for (int i = 0; i < SPECIES.loopBound(f.length); i += SPECIES.length()) {
            var av = FloatVector.fromArray(SPECIES, f, i);
            fres += av.reduceLanes(VectorOperators.ADD);
        }
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=8"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatAdd_64() {
        testFloatAddKernel(FloatVector.SPECIES_64, fa);
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=16"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatAdd_128() {
        testFloatAddKernel(FloatVector.SPECIES_128, fa);
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=32"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatAdd_256() {
        testFloatAddKernel(FloatVector.SPECIES_256, fa);
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=64"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatAdd_512() {
        testFloatAddKernel(FloatVector.SPECIES_512, fa);
    }

    // Test masked add reduction operation for floats
    @ForceInline
    public static void testFloatAddMaskedKernel(VectorSpecies SPECIES, float[] f, boolean[] m) {
        for (int i = 0; i < SPECIES.loopBound(f.length); i += SPECIES.length()) {
            var av = FloatVector.fromArray(SPECIES, f, i);
            fres += av.reduceLanes(VectorOperators.ADD, VectorMask.fromArray(SPECIES, m, i));
        }
    }

    // x86 has a 4-byte minimum vector width, so a 2-lane boolean mask cannot be loaded and the
    // masked reduction is not intrinsified there. AArch64 and RISC-V handle the 2-lane mask.
    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=8"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatAddMasked_64() {
        testFloatAddMaskedKernel(FloatVector.SPECIES_64, fa, ma);
    }

    // x86 needs SSE4.1 for the mask load and blend, and AVX2 for 256-bit and wider masks.
    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"sse4.1", "true", "asimd", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=16"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatAddMasked_128() {
        testFloatAddMaskedKernel(FloatVector.SPECIES_128, fa, ma);
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"avx2", "true", "asimd", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=32"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatAddMasked_256() {
        testFloatAddMaskedKernel(FloatVector.SPECIES_256, fa, ma);
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=64"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatAddMasked_512() {
        testFloatAddMaskedKernel(FloatVector.SPECIES_512, fa, ma);
    }

    // Test add reduction operation for doubles
    @ForceInline
    public static void testDoubleAddKernel(VectorSpecies SPECIES, double[] d) {
        for (int i = 0; i < SPECIES.loopBound(d.length); i += SPECIES.length()) {
            var av = DoubleVector.fromArray(SPECIES, d, i);
            dres += av.reduceLanes(VectorOperators.ADD);
        }
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VD, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=16"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testDoubleAdd_128() {
        testDoubleAddKernel(DoubleVector.SPECIES_128, da);
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VD, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=32"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testDoubleAdd_256() {
        testDoubleAddKernel(DoubleVector.SPECIES_256, da);
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VD, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=64"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testDoubleAdd_512() {
        testDoubleAddKernel(DoubleVector.SPECIES_512, da);
    }

    // Test masked add reduction operation for doubles
    @ForceInline
    public static void testDoubleAddMaskedKernel(VectorSpecies SPECIES, double[] d, boolean[] m) {
        for (int i = 0; i < SPECIES.loopBound(d.length); i += SPECIES.length()) {
            var av = DoubleVector.fromArray(SPECIES, d, i);
            dres += av.reduceLanes(VectorOperators.ADD, VectorMask.fromArray(SPECIES, m, i));
        }
    }

    // 2-lane masked double reduction: not intrinsified on x86 for the same reason as testFloatAddMasked_64
    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VD, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=16"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testDoubleAddMasked_128() {
        testDoubleAddMaskedKernel(DoubleVector.SPECIES_128, da, ma);
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VD, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"avx2", "true", "asimd", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=32"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testDoubleAddMasked_256() {
        testDoubleAddMaskedKernel(DoubleVector.SPECIES_256, da, ma);
    }

    @Test
    @IR(counts = {IRNode.ADD_REDUCTION_VD, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=64"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testDoubleAddMasked_512() {
        testDoubleAddMaskedKernel(DoubleVector.SPECIES_512, da, ma);
    }

    // Test mul reduction operation for floats
    // On aarch64, there are no direct vector mul reduction instructions for float/double mul reduction
    // and scalar instructions are emitted for 64-bit/128-bit vectors. Thus MulReductionVF/VD nodes are generated
    // only for vector length of 8B/16B on vectorAPI.
    @ForceInline
    public static void testFloatMulKernel(VectorSpecies SPECIES, float[] f) {
        for (int i = 0; i < SPECIES.loopBound(f.length); i += SPECIES.length()) {
            var av = FloatVector.fromArray(SPECIES, f, i);
            fres += av.reduceLanes(VectorOperators.MUL);
        }
    }

    @Test
    @IR(counts = {IRNode.MUL_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=8"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatMul_64() {
        testFloatMulKernel(FloatVector.SPECIES_64, fa);
    }

    @Test
    @IR(counts = {IRNode.MUL_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=16"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatMul_128() {
        testFloatMulKernel(FloatVector.SPECIES_128, fa);
    }

    // Test masked mul reduction operation for floats
    @ForceInline
    public static void testFloatMulMaskedKernel(VectorSpecies SPECIES, float[] f, boolean[] m) {
        for (int i = 0; i < SPECIES.loopBound(f.length); i += SPECIES.length()) {
            var av = FloatVector.fromArray(SPECIES, f, i);
            fres += av.reduceLanes(VectorOperators.MUL, VectorMask.fromArray(SPECIES, m, i));
        }
    }

    // 2-lane masked float multiply reduction: not intrinsified on x86 (see testFloatAddMasked_64)
    @Test
    @IR(counts = {IRNode.MUL_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=8"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatMulMasked_64() {
        testFloatMulMaskedKernel(FloatVector.SPECIES_64, fa, ma);
    }

    @Test
    @IR(counts = {IRNode.MUL_REDUCTION_VF, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"sse4.1", "true", "asimd", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=16"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testFloatMulMasked_128() {
        testFloatMulMaskedKernel(FloatVector.SPECIES_128, fa, ma);
    }

    // Test mul reduction operation for doubles
    @ForceInline
    public static void testDoubleMulKernel(VectorSpecies SPECIES, double[] d) {
        for (int i = 0; i < SPECIES.loopBound(d.length); i += SPECIES.length()) {
            var av = DoubleVector.fromArray(SPECIES, d, i);
            dres += av.reduceLanes(VectorOperators.MUL);
        }
    }

    @Test
    @IR(counts = {IRNode.MUL_REDUCTION_VD, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "sse2", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=16"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testDoubleMul_128() {
        testDoubleMulKernel(DoubleVector.SPECIES_128, da);
    }

    // Test masked mul reduction operation for doubles
    @ForceInline
    public static void testDoubleMulMaskedKernel(VectorSpecies SPECIES, double[] d, boolean[] m) {
        for (int i = 0; i < SPECIES.loopBound(d.length); i += SPECIES.length()) {
            var av = DoubleVector.fromArray(SPECIES, d, i);
            dres += av.reduceLanes(VectorOperators.MUL, VectorMask.fromArray(SPECIES, m, i));
        }
    }

    // 2-lane masked double multiply reduction: not intrinsified on x86 (see testFloatAddMasked_64)
    @Test
    @IR(counts = {IRNode.MUL_REDUCTION_VD, ">=1", "no_strict_order", ">=1"},
        failOn = {"requires_strict_order"},
        applyIfCPUFeatureOr = {"asimd", "true", "rvv", "true"},
        applyIf = {"MaxVectorSize", ">=16"},
        phase = CompilePhase.PRINT_IDEAL)
    public static void testDoubleMulMasked_128() {
        testDoubleMulMaskedKernel(DoubleVector.SPECIES_128, da, ma);
    }

    public static void main(String[] args) {
        TestFramework.runWithFlags("--add-modules=jdk.incubator.vector");
    }
}
