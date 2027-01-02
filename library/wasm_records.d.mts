// Use the literal metadata exported by an AID-generated module.d.mts.
interface Field {
  readonly name: string;
  readonly type: string;
}
interface Layout {
  readonly name: string;
  readonly fields: readonly Field[];
}
interface Domain {
  readonly name: string;
  readonly kind: string;
  readonly representation: string;
  readonly variants?: readonly {readonly name: string; readonly code: string}[];
}
interface Metadata {
  readonly format: 'aid.wasm';
  readonly version: 1;
  readonly records: readonly Layout[];
  readonly domains: readonly Domain[];
}
type Named<T, N extends string> = Extract<T, {readonly name: N}>;
type DomainOf<A extends Metadata> = A['domains'][number];
type Tag<A extends Metadata> = Extract<DomainOf<A>, {kind: 'enum' | 'error'}>;
type Scalar = 'i32' | 'u32' | 'i64' | 'u64' | 'f32' | 'f64';
type Available<A extends Metadata> = Scalar |
  Extract<DomainOf<A>, {kind: 'enum' | 'error' | 'value'}>['name'];
type Supported<A extends Metadata, R = A['records'][number]> =
  R extends Layout ? Exclude<R['fields'][number]['type'], Available<A>> extends never ?
    R['name'] : never : never;
type Width<T extends string> = T extends 'u64' | 'i64' ? bigint : number;
type Code<R extends string, C extends string> = R extends 'u64' ?
  C extends `${infer W extends bigint}` ? W : never :
  C extends `${infer W extends number}` ? W : never;
type Nominal<D extends Domain> = D['kind'] extends 'enum' | 'error' ?
  Code<D['representation'], NonNullable<D['variants']>[number]['code']> :
  D['kind'] extends 'value' ? Width<D['representation']> : never;
type ElementOf<A extends Metadata, K extends string> =
  K extends Scalar ? Width<K> : Nominal<Named<DomainOf<A>, K>>;

export type RecordValue<A extends Metadata, N extends Supported<A>> = {
  [F in Named<A['records'][number], N>['fields'][number] as F['name']]: ElementOf<A, F['type']>
};

export interface RecordView<T> {
  readonly ptr: number;
  readonly bytes: number;
  readonly alignment: number;
  readonly names: readonly (keyof T)[];
  readonly fields: Readonly<T>;
  get<K extends keyof T>(name: K): T[K];
  read(): T;
  write(row: T): void;
}

export interface RecordArray<T> {
  readonly ptr: number;
  readonly bytes: number;
  readonly length: number;
  readonly stride: number;
  readonly alignment: number;
  readonly names: readonly (keyof T)[];
  at(index: number): RecordView<T>;
  get<K extends keyof T>(index: number, name: K): T[K];
}

export declare function recordsAt<A extends Metadata, N extends Supported<A>>(
  abi: A, memory: WebAssembly.Memory, name: N, ptr: number, length: number
): RecordArray<RecordValue<A, N>>;

export declare function recordAt<A extends Metadata, N extends Supported<A>>(
  abi: A, memory: WebAssembly.Memory, name: N, ptr: number
): RecordView<RecordValue<A, N>>;

export declare function enumCodes<A extends Metadata, N extends Tag<A>['name']>(
  abi: A, name: N
): {
  readonly [V in NonNullable<Named<Tag<A>, N>['variants']>[number] as V['name']]:
    Code<Named<Tag<A>, N>['representation'], V['code']>
};
