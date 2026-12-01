import OddHighExponent.Certificate044

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk360 : Certificate := (P (P (P (P (P (S (State.search 4495 5760 47 3) chunk359) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 211 D) D)) D) (E (J 241 D) D)) D) D) (E (J 321 D) D)) (E (J 365 D) D)) D) (E (J 525 D) D)) D) D) (E (J 2173 D) D))) (E (J 61 (P (P D D) D)) D))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 187 D) D)) D) D) D) (E (J 225 D) D)) D) D) (E (J 275 D) D)) D) (E (J 329 D) D)) D) D) (E (J 497 D) D)) (E (J 615 D) D)) D) (E (J 1253 D) D)) D)) (E (J 65 (P D (E (J 4607 D) D))) D))) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) (E (J 183 D) D)) D) (E (J 191 D) D)) D) D) D) D) D) D) (E (J 235 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 295 D) D)) (E (J 313 D) D)) D) (E (J 359 D) D)) D) D) D) (E (J 535 D) D)) D) D) (E (J 937 D) D)) D) (E (J 2159 D) D)) D)) (E (J 79 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk360 : (State.search 4495 5760 37 3).Closed :=
  checkCertificate_sound cert_chunk360 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk361 : Certificate := (P (P (P (P (P (S (State.search 145 180 41 4) chunk357) D) (E (P (S (State.search 5365 6840 41 3) chunk358) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 109 D) D)) (E (J 117 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 161 D) D)) D) D) (E (J 231 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 207 D) D)) (E (J 233 D) D)) D) D) (E (J 417 D) D)) D) D) (E (J 27169 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P D D) D) (E (J 269 D) D)) (E (J 315 D) D)) D) D) (E (J 775 D) D)) D)) D)) D) D))) D) D) (E (P (P (S (State.search 4495 5760 37 3) chunk360) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 177 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 191 D) D)) D) D) (E (J 267 D) D)) (E (J 311 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P D (E (J 273 D) D)) D) (E (J 353 D) D)) D) D) (E (J 719 D) D)) (E (J 1187 D) D)) D)) D)) D) (E (J 63 (P (P (P (P (P D (E (J 473 D) D)) (E (J 579 D) D)) D) (E (J 1113 D) D)) D)) D)) (E (J 67 (P (P (P (P D D) (E (J 999 D) D)) (E (J 1615 D) D)) D)) D)) D) (E (J 81 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk361 : (State.search 145 180 31 4).Closed :=
  checkCertificate_sound cert_chunk361 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk362 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 69 D) D)) (E (J 73 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) (E (J 131 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) (E (J 221 D) D)) D) D) (E (J 461 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 95 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 129 D) D)) D) D) (E (J 157 D) D)) (E (J 173 D) D)) D) D) (E (J 257 D) D)) D) D) D)) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 259 D) D)) D) D) (E (J 509 D) D)) D) D)) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P D (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 305 D) D)) (E (J 365 D) D)) D) D) (E (J 1173 D) D)) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk362 : (State.search 4205 5226 37 4).Closed :=
  checkCertificate_sound cert_chunk362 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk363 : Certificate := (P (P (P (P (S (State.search 5 6 37 5) chunk353) D) D) (E (P (P (P (P (S (State.search 155 192 41 4) chunk354) D) (E (P (S (State.search 5735 7296 41 3) chunk355) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 93 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 153 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 457 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 169 D) D)) (E (J 187 D) D)) D) D) (E (J 289 D) D)) D) D) (E (J 925 D) D)) D)) D)) D) D))) D) D) (E (P (P (S (State.search 4805 5958 37 4) chunk356) D) D) D))) (E (S (State.search 145 180 31 4) chunk361) (E (P (P (P (S (State.search 4205 5226 37 4) chunk362) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 133 D) D)) D) D) D)) (E (P (P (P (P D (E (J 143 D) D)) D) D) (E (J 181 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) D) D) (E (J 277 D) D)) (E (J 327 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P D (E (J 255 D) D)) (E (J 283 D) D)) D) (E (J 371 D) D)) D) D) (E (J 801 D) D)) (E (J 1427 D) D)) D)) D)) D) (E (J 63 (P (P (P (P (P (P D D) (E (J 509 D) D)) (E (J 631 D) D)) D) (E (J 1321 D) D)) D)) D)) (E (J 67 (P (P (P (P (P D D) D) (E (J 1165 D) D)) (E (J 2093 D) D)) D)) D)) D) (E (J 83 D) D)) D) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk363 : (State.search 5 6 29 5).Closed :=
  checkCertificate_sound cert_chunk363 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk364 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 139 D) D)) D) (E (J 159 D) D)) D) D) (E (J 205 D) D)) (E (J 231 D) D)) D) D) (E (P D D) D))) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) (E (J 209 D) D)) D) (E (J 253 D) D)) D) D) (E (J 399 D) D)) (E (J 513 D) D)) D) D) (E (J 15187 D) D))) (E (J 53 (P (P (P D (E (J 663 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk364 : (State.search 4945 6336 47 3).Closed :=
  checkCertificate_sound cert_chunk364 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk365 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) (E (J 159 D) D)) D) D) D)) D) D) (E (P (P (P D (E (P D D) D)) D) D) D))) D) (E (P (S (State.search 4945 6336 47 3) chunk364) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 263 D) D)) D) D) D)) D) D) (E (J 53 (P (P (P (P D (E (J 507 D) D)) (E (J 703 D) D)) D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk365 : (State.search 115 144 43 4).Closed :=
  checkCertificate_sound cert_chunk365 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk366 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 141 D) D)) D) D) (E (J 177 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) (E (J 135 D) D)) D) D) (E (J 155 D) D)) (E (J 165 D) D)) D) (E (J 191 D) D)) D) D) (E (J 267 D) D)) (E (J 311 D) D)) D) D) (E (P D D) D))) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 197 D) D)) D) D) (E (J 247 D) D)) (E (J 273 D) D)) D) (E (J 353 D) D)) D) D) (E (J 719 D) D)) (E (J 1185 D) D)) D)) (E (J 57 (P (P D (E (J 1057 D) D)) (E (J 2501 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk366 : (State.search 4715 6048 47 3).Closed :=
  checkCertificate_sound cert_chunk366 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk367 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) (E (J 197 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 175 D) D)) (E (J 187 D) D)) D) (E (J 221 D) D)) D) D) (E (J 325 D) D)) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) D)) (E (J 289 D) D)) D) (E (J 381 D) D)) D) D) (E (J 847 D) D)) (E (J 1579 D) D)) D)) (E (J 57 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk367 : (State.search 4255 5472 53 3).Closed :=
  checkCertificate_sound cert_chunk367 _ (by decide +kernel)

end OddHighExponent
