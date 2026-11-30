import OddValuation17.Certificate161

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1296 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 159 D) D)) D) D) D) (E (J 187 D) D)) D) D) (E (J 219 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1296 : (State.search 54575 70680 79 3).Closed :=
  checkCertificate_sound cert_chunk1296 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1297 : Certificate := (P (P (P (P (P (P (S (State.search 54575 70680 79 3) chunk1296) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) (E (J 191 D) D)) D) D) D) (E (J 231 D) D)) D) D) (E (J 285 D) D)) D) (E (J 343 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 159 D) D)) D) (E (J 167 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 205 D) D)) D) D) D) (E (J 253 D) D)) D) D) (E (J 319 D) D)) D) (E (J 395 D) D)) D) D) (E (J 665 D) D)) D)) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) D) D) D) D) D) D) (E (J 183 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 249 D) D)) D) D) D) (E (J 321 D) D)) D) D) (E (J 433 D) D)) D) (E (J 587 D) D)) D) D) (E (J 1481 D) D)) (E (J 3401 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1297 : (State.search 54575 70680 67 3).Closed :=
  checkCertificate_sound cert_chunk1297 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1298 : Certificate := (P (P (P (P (P (P (S (State.search 925 1178 71 4) chunk1292) D) (E (P (P (S (State.search 61975 80104 73 3) chunk1293) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 221 D) D)) D) D) (E (J 285 D) D)) D)) D) D)) D) D) (E (P (P (S (State.search 56425 73036 67 3) chunk1295) D) D) D)) (E (P (P (P (S (State.search 54575 70680 67 3) chunk1297) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 191 D) D)) D) (E (J 199 D) D)) D) D) D) D) D) D) (E (J 247 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 315 D) D)) (E (J 335 D) D)) D) (E (J 387 D) D)) D) D) D) (E (J 601 D) D)) D) D) (E (J 1165 D) D)) D) (E (J 3905 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1298 : (State.search 925 1178 59 4).Closed :=
  checkCertificate_sound cert_chunk1298 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1299 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 113 D) D)) D)) D) (E (P (P (P (P (P D (E D D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 137 D) D)) D) (E (J 145 D) D)) (E (J 147 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 245 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1299 : (State.search 49025 63612 83 3).Closed :=
  checkCertificate_sound cert_chunk1299 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1300 : Certificate := (P (P (P (P (P (P (S (State.search 49025 63612 83 3) chunk1299) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 229 D) D)) D) D) D) (E (J 289 D) D)) D) D) (E (J 377 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 173 D) D)) D) D) D) D) D) D) (E (J 209 D) D)) D) (E (J 223 D) D)) (E (J 231 D) D)) D) (E (J 253 D) D)) (E (J 265 D) D)) D) (E (J 299 D) D)) D) D) D) (E (J 411 D) D)) D) D) (E (J 613 D) D)) D) (E (J 975 D) D)) D) D) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 243 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 297 D) D)) D) (E (J 337 D) D)) D) D) D) (E (J 487 D) D)) D) D) (E (J 801 D) D)) D) (E (J 1549 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1300 : (State.search 49025 63612 71 3).Closed :=
  checkCertificate_sound cert_chunk1300 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1301 : Certificate := (P (P (P (P (P (P (S (State.search 49025 63612 71 3) chunk1300) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 209 D) D)) D) (E (J 219 D) D)) D) D) D) D) D) D) (E (J 279 D) D)) D) (E (J 305 D) D)) (E (J 323 D) D)) D) (E (J 365 D) D)) (E (J 393 D) D)) D) (E (J 467 D) D)) D) D) D) (E (J 817 D) D)) D) D) (E (J 2385 D) D)) D)) D)) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 299 D) D)) D) (E (J 321 D) D)) D) D) D) D) D) D) (E (J 467 D) D)) D) (E (J 549 D) D)) (E (J 607 D) D)) D) (E (J 775 D) D)) (E (J 911 D) D)) D) (E (J 1441 D) D)) D) D) D)) D)) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 319 D) D)) D) D) (E (J 357 D) D)) D) (E (J 391 D) D)) D) D) D) D) D) D) (E (J 627 D) D)) D) (E (J 787 D) D)) (E (J 907 D) D)) D) (E (J 1349 D) D)) (E (J 1815 D) D)) D) (E (J 6817 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1301 : (State.search 49025 63612 59 3).Closed :=
  checkCertificate_sound cert_chunk1301 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1302 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 145 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 147 D) D)) D) (E (J 155 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 175 D) D)) D) (E (J 187 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 205 D) D)) D) (E (J 219 D) D)) (E (J 229 D) D)) D) (E (J 249 D) D)) (E (J 261 D) D)) D) (E (J 291 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1302 : (State.search 43475 56544 89 3).Closed :=
  checkCertificate_sound cert_chunk1302 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1303 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 43475 56544 89 3) chunk1302) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) D) D) D) D) D) (E (J 245 D) D)) D) (E (J 267 D) D)) (E (J 279 D) D)) D) (E (J 311 D) D)) (E (J 331 D) D)) D) (E (J 381 D) D)) D) D) D) (E (J 587 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 225 D) D)) D) D) D) D) D) D) (E (J 289 D) D)) D) (E (J 319 D) D)) (E (J 337 D) D)) D) (E (J 383 D) D)) (E (J 413 D) D)) D) (E (J 497 D) D)) D) D) D) (E (J 911 D) D)) D) D) (E (J 3401 D) D)) D) D)) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 275 D) D)) D) (E (J 293 D) D)) D) D) D) D) D) D) (E (J 411 D) D)) D) (E (J 473 D) D)) (E (J 515 D) D)) D) (E (J 631 D) D)) (E (J 719 D) D)) D) (E (J 1013 D) D)) D) D) D) (E (J 14267 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1303 : (State.search 43475 56544 73 3).Closed :=
  checkCertificate_sound cert_chunk1303 _ (by decide +kernel)

end OddValuation17
