import OddValuation17.Certificate159

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1280 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 141 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 195 D) D)) D) D) (E (J 245 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1280 : (State.search 60475 78120 71 3).Closed :=
  checkCertificate_sound cert_chunk1280 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1281 : Certificate := (P (P (P (P (P (S (State.search 60475 78120 71 3) chunk1280) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) D) D) D) (E (J 175 D) D)) D) D) (E (J 205 D) D)) D) (E (J 233 D) D)) D) D) (E (J 307 D) D)) (E (J 349 D) D)) D) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 291 D) D)) D) (E (J 353 D) D)) D) D) (E (J 555 D) D)) (E (J 705 D) D)) D) (E (J 1693 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1281 : (State.search 60475 78120 61 3).Closed :=
  checkCertificate_sound cert_chunk1281 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1282 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 103 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 151 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 165 D) D)) D) D) (E (J 191 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 199 D) D)) D) D) (E (J 237 D) D)) D) (E (J 277 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1282 : (State.search 54325 70308 73 3).Closed :=
  checkCertificate_sound cert_chunk1282 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1283 : Certificate := (P (P (P (S (State.search 54325 70308 73 3) chunk1282) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 215 D) D)) D) D) (E (J 261 D) D)) D) (E (J 311 D) D)) D) D) (E (J 457 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) D) D) D) D) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) D) D) D) (E (J 263 D) D)) D) D) (E (J 333 D) D)) D) (E (J 419 D) D)) D) D) (E (J 735 D) D)) (E (J 1021 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1283 : (State.search 54325 70308 67 3).Closed :=
  checkCertificate_sound cert_chunk1283 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1284 : Certificate := (P (P (P (P (S (State.search 54325 70308 67 3) chunk1283) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 175 D) D)) D) D) D) D) D) D) (E (J 211 D) D)) D) (E (J 227 D) D)) (E (J 237 D) D)) D) (E (J 259 D) D)) (E (J 273 D) D)) D) (E (J 305 D) D)) D) D) D) (E (J 425 D) D)) D) D) (E (J 647 D) D)) D) (E (J 1061 D) D)) D) D)) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 185 D) D)) D) (E (J 195 D) D)) D) D) D) D) D) D) (E (J 239 D) D)) D) (E (J 259 D) D)) (E (J 271 D) D)) D) (E (J 301 D) D)) (E (J 319 D) D)) D) (E (J 367 D) D)) D) D) D) (E (J 555 D) D)) D) D) (E (J 1001 D) D)) D) (E (J 2531 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1284 : (State.search 54325 70308 59 3).Closed :=
  checkCertificate_sound cert_chunk1284 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1285 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 111 D) D)) D)) D) (E (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 125 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 133 D) D)) D) (E (J 141 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 167 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 233 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1285 : (State.search 48175 62496 83 3).Closed :=
  checkCertificate_sound cert_chunk1285 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1286 : Certificate := (P (P (P (P (P (P (S (State.search 48175 62496 83 3) chunk1285) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 217 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 349 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) D) D) D) D) (E (J 199 D) D)) D) (E (J 213 D) D)) (E (J 221 D) D)) D) (E (J 241 D) D)) (E (J 251 D) D)) D) (E (J 281 D) D)) D) D) D) (E (J 379 D) D)) D) D) (E (J 543 D) D)) D) (E (J 809 D) D)) D) D) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 215 D) D)) D) (E (J 231 D) D)) (E (J 241 D) D)) D) (E (J 265 D) D)) (E (J 279 D) D)) D) (E (J 315 D) D)) D) D) D) (E (J 441 D) D)) D) D) (E (J 685 D) D)) D) (E (J 1169 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1286 : (State.search 48175 62496 71 3).Closed :=
  checkCertificate_sound cert_chunk1286 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1287 : Certificate := (P (P (P (P (P (P (S (State.search 48175 62496 71 3) chunk1286) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 263 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 339 D) D)) (E (J 363 D) D)) D) (E (J 425 D) D)) D) D) D) (E (J 699 D) D)) D) D) (E (J 1591 D) D)) D) (E (J 38651 D) D))) D)) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 281 D) D)) D) (E (J 301 D) D)) D) D) D) D) D) D) (E (J 425 D) D)) D) (E (J 493 D) D)) (E (J 539 D) D)) D) (E (J 667 D) D)) (E (J 765 D) D)) D) (E (J 1107 D) D)) D) D) D)) D)) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 299 D) D)) D) D) (E (J 331 D) D)) D) (E (J 361 D) D)) D) D) D) D) D) D) (E (J 555 D) D)) D) (E (J 675 D) D)) (E (J 763 D) D)) D) (E (J 1051 D) D)) (E (J 1315 D) D)) D) (E (J 2807 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1287 : (State.search 48175 62496 59 3).Closed :=
  checkCertificate_sound cert_chunk1287 _ (by decide +kernel)

end OddValuation17
