import OddValuation17.Certificate133

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1072 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 111 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 137 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 171 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 177 D) D)) D) D) (E (J 207 D) D)) D) (E (J 237 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 225 D) D)) D) (E (J 261 D) D)) D) D) (E (J 357 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1072 : (State.search 84835 109728 71 3).Closed :=
  checkCertificate_sound cert_chunk1072 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1073 : Certificate := (P (P (P (P (P (P (S (State.search 84835 109728 71 3) chunk1072) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) (E (J 175 D) D)) D) (E (J 187 D) D)) D) D) D) (E (J 227 D) D)) D) D) (E (J 277 D) D)) D) (E (J 333 D) D)) D) D) (E (J 509 D) D)) (E (J 631 D) D)) D) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 207 D) D)) D) (E (J 223 D) D)) (E (J 233 D) D)) D) (E (J 257 D) D)) D) D) D) (E (J 339 D) D)) D) D) (E (J 465 D) D)) D) (E (J 647 D) D)) D) D) (E (J 1925 D) D)) (E (J 7197 D) D))) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 209 D) D)) D) (E (J 225 D) D)) (E (J 233 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 301 D) D)) D) D) D) (E (J 415 D) D)) D) D) (E (J 623 D) D)) D) (E (J 999 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1073 : (State.search 84835 109728 59 3).Closed :=
  checkCertificate_sound cert_chunk1073 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1074 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P D (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 161 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 213 D) D)) D) D) (E (J 257 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 175 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 217 D) D)) D) D) D) (E (J 271 D) D)) D) D) (E (J 349 D) D)) D) (E (J 441 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1074 : (State.search 77615 100584 73 3).Closed :=
  checkCertificate_sound cert_chunk1074 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1075 : Certificate := (P (P (P (P (P (P (S (State.search 77615 100584 73 3) chunk1074) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 217 D) D)) D) (E (J 237 D) D)) D) D) D) (E (J 303 D) D)) D) D) (E (J 401 D) D)) D) (E (J 531 D) D)) D) D) (E (J 1165 D) D)) D)) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 251 D) D)) (E (J 263 D) D)) D) (E (J 295 D) D)) D) D) D) (E (J 405 D) D)) D) D) (E (J 603 D) D)) D) (E (J 947 D) D)) D) D) (E (J 34661 D) D))) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 295 D) D)) D) (E (J 327 D) D)) (E (J 345 D) D)) D) (E (J 395 D) D)) (E (J 427 D) D)) D) (E (J 517 D) D)) D) D) D) (E (J 983 D) D)) D) D) (E (J 4697 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1075 : (State.search 77615 100584 61 3).Closed :=
  checkCertificate_sound cert_chunk1075 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1076 : Certificate := (P (P (P (P (P (S (State.search 1805 2286 53 4) chunk1071) D) D) (E (P (P (P (P (P (S (State.search 84835 109728 59 3) chunk1073) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 347 D) D)) D) (E (J 389 D) D)) (E (J 417 D) D)) D) (E (J 491 D) D)) (E (J 543 D) D)) D) (E (J 695 D) D)) D) D) D) (E (J 1921 D) D)) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (S (State.search 77615 100584 61 3) chunk1075) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 353 D) D)) D) (E (J 397 D) D)) (E (J 427 D) D)) D) (E (J 505 D) D)) (E (J 559 D) D)) D) (E (J 721 D) D)) D) D) D) (E (J 2131 D) D)) D)) D)) D) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 1055 D) D)) D) (E (J 1599 D) D)) (E (J 2197 D) D)) D) (E (J 10465 D) D))) D)) D) D) (E (J 133 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1076 : (State.search 1805 2286 43 4).Closed :=
  checkCertificate_sound cert_chunk1076 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1077 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 137 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 169 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 195 D) D)) D) D) D) (E (J 239 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 221 D) D)) D) D) D) (E (J 279 D) D)) D) D) (E (J 359 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 287 D) D)) D) D) D) (E (J 389 D) D)) D) D) (E (J 567 D) D)) D) (E (J 863 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1077 : (State.search 74005 96012 73 3).Closed :=
  checkCertificate_sound cert_chunk1077 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1078 : Certificate := (P (P (P (P (P (P (S (State.search 74005 96012 73 3) chunk1077) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 237 D) D)) (E (J 247 D) D)) D) (E (J 271 D) D)) (E (J 285 D) D)) D) (E (J 323 D) D)) D) D) D) (E (J 457 D) D)) D) D) (E (J 725 D) D)) D) (E (J 1287 D) D)) D) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 269 D) D)) D) (E (J 295 D) D)) (E (J 309 D) D)) D) (E (J 349 D) D)) (E (J 373 D) D)) D) (E (J 441 D) D)) D) D) D) (E (J 739 D) D)) D) D) (E (J 1817 D) D)) D)) D)) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 439 D) D)) D) (E (J 513 D) D)) (E (J 561 D) D)) D) (E (J 705 D) D)) (E (J 813 D) D)) D) (E (J 1213 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1078 : (State.search 74005 96012 61 3).Closed :=
  checkCertificate_sound cert_chunk1078 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1079 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 189 D) D)) D)) D) (E (P (P (P D (E (J 205 D) D)) (E (J 213 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 233 D) D)) D) (E (J 253 D) D)) (E (J 267 D) D)) D) (E (J 299 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 273 D) D)) (E (J 285 D) D)) D) (E (J 319 D) D)) (E (J 339 D) D)) D) (E (J 393 D) D)) D) D) D) (E (J 617 D) D)) D) D) D)) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 327 D) D)) (E (J 345 D) D)) D) (E (J 395 D) D)) (E (J 427 D) D)) D) (E (J 517 D) D)) D) D) D) (E (J 981 D) D)) D) D) (E (J 4631 D) D))) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1079 : (State.search 66785 86868 77 3).Closed :=
  checkCertificate_sound cert_chunk1079 _ (by decide +kernel)

end OddValuation17
