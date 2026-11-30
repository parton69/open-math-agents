import OddValuation17.Certificate163

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1312 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 121 D) D)) D) D)) (E (P (P (P (P D (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) (E (J 145 D) D)) (E (J 147 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 245 D) D)) D) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1312 : (State.search 56575 73408 81 3).Closed :=
  checkCertificate_sound cert_chunk1312 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1313 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 123 D) D)) (E (J 127 D) D)) D) D)) (E (P (P (P (P D (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 171 D) D)) D) (E (J 185 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 179 D) D)) D) (E (J 191 D) D)) (E (J 199 D) D)) D) (E (J 217 D) D)) D) D) D) (E (J 271 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1313 : (State.search 55025 71424 83 3).Closed :=
  checkCertificate_sound cert_chunk1313 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1314 : Certificate := (P (P (P (P (S (State.search 775 992 79 4) chunk1311) D) D) (E (P (P (P (S (State.search 56575 73408 81 3) chunk1312) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 227 D) D)) D) D) D) (E (J 289 D) D)) D) D) (E (J 375 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (S (State.search 55025 71424 83 3) chunk1313) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 227 D) D)) D) (E (J 249 D) D)) D) D) D) (E (J 323 D) D)) D) D) (E (J 437 D) D)) D) D)) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 225 D) D)) D) (E (J 243 D) D)) (E (J 255 D) D)) D) (E (J 279 D) D)) (E (J 295 D) D)) D) (E (J 335 D) D)) D) D) D) (E (J 485 D) D)) D) D) (E (J 797 D) D)) D) (E (J 1535 D) D)) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1314 : (State.search 775 992 71 4).Closed :=
  checkCertificate_sound cert_chunk1314 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1315 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 131 D) D)) D)) D) (E (P (P (P (P D D) (E (J 139 D) D)) (E (J 141 D) D)) D) D)) (E (P (P (P (P (P D D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 191 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 229 D) D)) (E (J 239 D) D)) D) (E (J 265 D) D)) D) D) D) (E (J 349 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1315 : (State.search 51925 67456 83 3).Closed :=
  checkCertificate_sound cert_chunk1315 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1316 : Certificate := (P (P (P (P (P (P (S (State.search 51925 67456 83 3) chunk1315) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 217 D) D)) D) (E (J 233 D) D)) (E (J 241 D) D)) D) (E (J 265 D) D)) (E (J 279 D) D)) D) (E (J 315 D) D)) D) D) D) (E (J 443 D) D)) D) D) (E (J 689 D) D)) D) D)) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 277 D) D)) D) (E (J 305 D) D)) (E (J 323 D) D)) D) (E (J 365 D) D)) (E (J 391 D) D)) D) (E (J 465 D) D)) D) D) D) (E (J 813 D) D)) D) D) (E (J 2353 D) D)) D)) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 311 D) D)) D) (E (J 345 D) D)) (E (J 367 D) D)) D) (E (J 423 D) D)) (E (J 461 D) D)) D) (E (J 567 D) D)) D) D) D) (E (J 1179 D) D)) D) D) (E (J 22479 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1316 : (State.search 51925 67456 71 3).Closed :=
  checkCertificate_sound cert_chunk1316 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1317 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 151 D) D)) D) D)) (E (P (P (P D (E (J 155 D) D)) D) (E (J 163 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 197 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 225 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 217 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 267 D) D)) (E (J 283 D) D)) D) (E (J 319 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1317 : (State.search 47275 61504 89 3).Closed :=
  checkCertificate_sound cert_chunk1317 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1318 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 47275 61504 89 3) chunk1317) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 265 D) D)) D) (E (J 289 D) D)) (E (J 305 D) D)) D) (E (J 341 D) D)) (E (J 365 D) D)) D) (E (J 429 D) D)) D) D) D) (E (J 707 D) D)) D) D) D)) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 315 D) D)) D) (E (J 351 D) D)) (E (J 373 D) D)) D) (E (J 431 D) D)) (E (J 469 D) D)) D) (E (J 579 D) D)) D) D) D) (E (J 1235 D) D)) D) D) (E (J 153653 D) D))) D)) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 321 D) D)) D) D) D) D) D) D) (E (J 465 D) D)) D) (E (J 547 D) D)) (E (J 605 D) D)) D) (E (J 773 D) D)) (E (J 905 D) D)) D) (E (J 1429 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1318 : (State.search 47275 61504 73 3).Closed :=
  checkCertificate_sound cert_chunk1318 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1319 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 165 D) D)) D) D)) (E (P (P (P (P D D) (E (J 169 D) D)) D) (E (J 179 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 179 D) D)) D) (E (J 191 D) D)) (E (J 197 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 221 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 201 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 243 D) D)) (E (J 255 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 247 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 313 D) D)) (E (J 335 D) D)) D) (E (J 387 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1319 : (State.search 45725 59520 89 3).Closed :=
  checkCertificate_sound cert_chunk1319 _ (by decide +kernel)

end OddValuation17
