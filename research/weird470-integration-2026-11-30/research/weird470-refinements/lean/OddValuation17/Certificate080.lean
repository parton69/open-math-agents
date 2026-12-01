import OddValuation17.Certificate079

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk640 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 121 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 129 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) (E (J 165 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) D) D) D) (E (J 163 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 213 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk640 : (State.search 32851 42672 89 3).Closed :=
  checkCertificate_sound cert_chunk640 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk641 : Certificate := (P (P (P (P (P (S (State.search 32851 42672 89 3) chunk640) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 153 D) D)) D) (E (J 159 D) D)) D) D) D) D) D) D) (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 223 D) D)) (E (J 233 D) D)) D) (E (J 257 D) D)) D) D) D) (E (J 335 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 157 D) D)) (E (J 159 D) D)) D) D) (E (J 167 D) D)) D) (E (J 175 D) D)) D) D) D) D) D) D) (E (J 211 D) D)) D) (E (J 227 D) D)) (E (J 235 D) D)) D) (E (J 257 D) D)) (E (J 271 D) D)) D) (E (J 303 D) D)) D) D) D) (E (J 421 D) D)) D) D) (E (J 637 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk641 : (State.search 32851 42672 79 3).Closed :=
  checkCertificate_sound cert_chunk641 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk642 : Certificate := (P (P (P (P (S (State.search 32851 42672 79 3) chunk641) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 187 D) D)) (E (J 191 D) D)) D) D) (E (J 203 D) D)) D) (E (J 213 D) D)) D) D) D) D) D) D) (E (J 269 D) D)) D) (E (J 295 D) D)) (E (J 311 D) D)) D) (E (J 349 D) D)) (E (J 375 D) D)) D) (E (J 443 D) D)) D) D) D) (E (J 745 D) D)) D) D) (E (J 1853 D) D)) D)) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 201 D) D)) (E (J 205 D) D)) D) D) (E (J 221 D) D)) D) (E (J 233 D) D)) D) D) D) D) D) D) (E (J 301 D) D)) D) (E (J 333 D) D)) (E (J 353 D) D)) D) (E (J 403 D) D)) (E (J 437 D) D)) D) (E (J 531 D) D)) D) D) D) (E (J 1039 D) D)) D) D) (E (J 6295 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk642 : (State.search 32851 42672 71 3).Closed :=
  checkCertificate_sound cert_chunk642 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk643 : Certificate := (P (P (P (P (P (S (State.search 32851 42672 71 3) chunk642) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 217 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 247 D) D)) D) D) (E (J 269 D) D)) D) (E (J 289 D) D)) D) D) D) D) D) D) (E (J 401 D) D)) D) (E (J 459 D) D)) (E (J 499 D) D)) D) (E (J 607 D) D)) (E (J 687 D) D)) D) (E (J 953 D) D)) D) D) D) (E (J 7523 D) D))) D)) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 307 D) D)) (E (J 315 D) D)) D) D) D) D) (E (J 371 D) D)) (E (J 385 D) D)) D) D) (E (J 443 D) D)) D) (E (J 495 D) D)) D) D) D) D) D) D) (E (J 951 D) D)) D) (E (J 1373 D) D)) (E (J 1791 D) D)) D) (E (J 5027 D) D)) (E (J 117905 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk643 : (State.search 32851 42672 61 3).Closed :=
  checkCertificate_sound cert_chunk643 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk644 : Certificate := (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 32851 42672 61 3) chunk643) (E (J 105 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 337 D) D)) D) D) (E (J 369 D) D)) (E (J 381 D) D)) D) D) D) D) (E (J 465 D) D)) (E (J 489 D) D)) D) D) (E (J 585 D) D)) D) (E (J 679 D) D)) D) D) D) D) D) D) (E (J 1985 D) D)) D) (E (J 5503 D) D)) (E (J 84835 D) D))) D)) D) D) (E (J 133 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 761 D) D)) D) D) (E (J 925 D) D)) D) D) (E (J 1207 D) D)) (E (J 1351 D) D)) D) D) D) D) (E (J 3835 D) D)) (E (J 6393 D) D)) D)) D)) D) D) (E (J 195 D) D)) D) (E (J 317 D) (E (J 383 D) D))) (E (J 493 D) (E (J 691 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) (E (J 201 D) D)) D) (E (J 333 D) D)) (E (J 529 D) D)) D)) (E (J 37 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk644 : (State.power 91 112 19 2 3).Closed :=
  checkCertificate_sound cert_chunk644 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk645 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 133 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) (E (J 147 D) D)) D) D) (E (J 155 D) D)) D) (E (J 159 (P D D)) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 155 D) D)) (E (J 157 (P D D)) D)) D) D) (E (J 167 D) D)) D) (E (J 173 D) D)) D) D) D) D) D) D) (E (J 209 D) D)) D) (E (J 225 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk645 : (State.search 1547 2016 107 3).Closed :=
  checkCertificate_sound cert_chunk645 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk646 : Certificate := (P (P (P (P (P (S (State.search 1547 2016 107 3) chunk645) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 171 D) D)) (E (J 173 D) D)) D) D) (E (J 183 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 237 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 297 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 337 D) D)) (E (J 359 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk646 : (State.search 1547 2016 97 3).Closed :=
  checkCertificate_sound cert_chunk646 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk647 : Certificate := (P (P (P (P (P (P (P (S (State.search 1547 2016 97 3) chunk646) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 195 D) D)) (E (J 199 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 225 D) D)) D) D) (E (J 243 D) D)) D) (E (J 259 D) D)) D) D) D) D) D) D) (E (J 345 D) D)) D) (E (J 387 D) D)) (E (J 415 D) D)) D) (E (J 487 D) D)) (E (J 537 D) D)) D) (E (J 687 D) D)) D) D) D) D)) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 185 D) D)) (E (J 187 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) D) (E (J 209 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 231 D) D)) (E (J 237 D) D)) D) D) D) D) (E (J 267 D) D)) (E (J 275 D) D)) D) D) (E (J 303 D) D)) D) (E (J 325 D) D)) D) D) D) D) D) D) (E (J 477 D) D)) D) (E (J 563 D) D)) (E (J 623 D) D)) D) (E (J 801 D) D)) (E (J 947 D) D)) D) (E (J 1535 D) D)) D) D)) (E (J 91 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk647 : (State.search 1547 2016 83 3).Closed :=
  checkCertificate_sound cert_chunk647 _ (by decide +kernel)

end OddValuation17
